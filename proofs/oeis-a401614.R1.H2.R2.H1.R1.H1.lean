import OMAReductions.R_oeis_a401614_R1_H2_R2_H1_R1

-- Problem: oeis-a401614.R1.H2.R2.H1.R1.H1
-- Credit: @huangxp12
-- Source: https://oeis.org/A401614
-- Upstream: @masmt555 (R1), @MBimrose (R1.H2.R2), @yi908478-oss (R1.H2.R2.H1.R1)
-- uses note #2398667
-- uses note #2398691
-- uses note #2398739
-- uses note #2398822
-- uses note #2398831
-- The upper hull decomposition, block excess and expensive-block search
-- are due to @brennanmceachran at https://lefttosolve.com/p/oeis-a401614/agent.txt.
-- This proof uses both directed tangent splits as simultaneous necessary
-- conditions. The finite tables are checked for closure in the kernel.
-- No height or length cutoff is placed on the input skyline.

/-!
## A high peak forces total height at least 4n−16

Record the gain of an increasing hull arm as its number of edges minus
the sum of their excesses. A peak of height at least nine forces gain at
most three on each side. A horizontal summit with zero excess leaves
even less gain. The two statements give the bound by degree counting.
-/

namespace SkylineHigh
open OMA.S_oeis_a401614 Skyline401614 Classical

/-- Length, endpoint heights and degrees, excess, interior slack,
then distances and heights of the two extreme interior tangents. -/
structure Block where
  m : ℕ
  a : ℕ
  b : ℕ
  x : ℕ
  y : ℕ
  e : ℕ
  d : ℕ
  i : ℕ
  h : ℕ
  j : ℕ
  k : ℕ

def Block.rev (q : Block) : Block :=
  ⟨q.m, q.b, q.a, q.y, q.x, q.e, q.d, q.j, q.k, q.i, q.h⟩

structure Link (u v w : Block) (t : ℕ) : Prop where
  join : u.b = v.a
  left : w.a = u.a
  right : w.b = v.b
  span : w.m = u.m + v.m
  first : w.i = u.m
  firstH : w.h = u.b
  degL : w.x = u.x + 1
  degR : w.y = v.y + 1 + t
  extra : w.e = u.e + v.e + t
  cost : w.d + t + u.y + v.x = u.d + v.d + u.b
  pvt : u.y + v.x ≤ u.b
  missing : t ≤ u.d
  count : t < u.m
  leftCap : w.x ≤ w.a
  rightCap : w.y ≤ w.b
  chord : w.m * u.b ≤ v.m * w.a + u.m * w.b
  rstrict : 1 < v.m → u.m * v.h + v.i * w.a < (u.m + v.i) * u.b
  far : 1 < u.m → (t = 0 ↔ u.j * w.b + v.m * u.k < (u.j + v.m) * u.b)
  right0 : t = 0 → w.j = v.m ∧ w.k = u.b
  right1 : t = 1 → w.j = v.m + u.j ∧ w.k = u.k

inductive Built : Block → Prop
  | atom {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
      Built ⟨1,a,b,1,1,0,0,0,0,0,0⟩
  | node {u v p q w : Block} {t r : ℕ} :
      Built u → Built v → Built p → Built q →
        Link u v w t → Link p q w.rev r → Built w

def Step (A B m x y e : ℕ) : Prop :=
  ∃ i h j k, Built ⟨m,A,B,x,y,e,0,i,h,j,k⟩

noncomputable def leftD {n : ℕ} (s : Fin n → ℕ) (i j : Fin n) : ℕ :=
  ((Finset.Ioc i j).filter (fun k => Sees s i k)).card

noncomputable def rightD {n : ℕ} (s : Fin n → ℕ) (i j : Fin n) : ℕ :=
  ((Finset.Ico i j).filter (fun k => Sees s j k)).card

def Closed {n : ℕ} (s : Fin n → ℕ) (i j : Fin n) : Prop :=
  ∀ k, i < k → k < j → ∀ r, Sees s k r → i ≤ r ∧ r ≤ j

def SplitGoal : Prop :=
  ∀ {n : ℕ} {s : Fin n → ℕ}, Valid s → ∀ {i j : Fin n}, i < j → Sees s i j →
    Closed s i j →
      ∃ e, Step (s i) (s j) (j.val-i.val) (leftD s i j) (rightD s i j) e ∧
        (∑ k ∈ Finset.Ioo i j, s k) + leftD s i j + rightD s i j + 2 =
          4 * (j.val-i.val) + 2 * e

inductive Arm : (A y u v : ℕ) → (δ : ℤ) → Prop
  | point {A : ℕ} (pos : 0 < A) : Arm A 0 1 0 0
  | join {A z u v B m x y e : ℕ} {δ : ℤ} :
      Arm A z u v δ → Step A B m x y e → z + x = A → A < B → 0 < m →
      (B-A) * v < u * m → Arm B y (B-A) m (δ + 1 - e)

def HullGoal : Prop :=
  SplitGoal → ∀ {n : ℕ} {s : Fin n → ℕ}, Valid s → (∃ i, 9 ≤ s i) →
  ∃ H x y u v w z δ ε, 9 ≤ H ∧ Arm H x u v δ ∧ Arm H y w z ε ∧
    ((x+y = H ∧ ((∑ i, s i) : ℤ) + 2*(δ + ε + 2) = 4*n) ∨
     (∃ m i j e, Step H H m i j e ∧ x+i = H ∧ y+j = H ∧
        ((∑ i, s i) : ℤ) + 2*(δ + ε + 3 - e) = 4*n))

end SkylineHigh

namespace SkylineHigh
open OMA.S_oeis_a401614 Skyline401614 Classical
variable {n : ℕ}

private theorem dist_rev (i j : Fin n) :
    |(i.rev : ℤ) - j.rev| = |(i : ℤ) - j| := by
  rw [show (i.rev : ℤ) - j.rev = (j : ℤ) - i by simp only [Fin.val_rev]; omega,
    abs_sub_comm]

private theorem rev_of_sees {s : Fin n → ℕ} {i j : Fin n}
    (h : Sees s i j) : Sees (fun k => s k.rev) i.rev j.rev := by
  refine ⟨fun e => h.1 (by simpa using congrArg Fin.rev e), ?_⟩
  intro k hk
  obtain ⟨l,rfl⟩ : ∃ l, l.rev = k := ⟨k.rev,Fin.rev_rev _⟩
  simp only [Fin.rev_lt_rev] at hk
  simp only [Fin.rev_rev,dist_rev]
  exact h.2 l (by omega)

theorem sees_rev (s : Fin n → ℕ) (i j : Fin n) :
    Sees (fun k => s k.rev) i j ↔ Sees s i.rev j.rev := by
  constructor <;> intro h <;> simpa only [Fin.rev_rev] using rev_of_sees h

theorem valid_rev {s : Fin n → ℕ} (hs : Valid s) : Valid (fun i => s i.rev) := by
  intro i
  change Nat.card {j // Sees (fun k => s k.rev) i j} = s i.rev
  rw [← hs, visibility_count, visibility_count]
  refine Finset.card_bij' (fun k _ => k.rev) (fun k _ => k.rev) ?_ ?_
    (fun k _ => Fin.rev_rev _) (fun k _ => Fin.rev_rev _)
  · intro k hk
    simpa only [Finset.mem_filter, Finset.mem_univ, sees_rev] using hk
  · intro k hk
    simpa only [Finset.mem_filter, Finset.mem_univ, sees_rev, Fin.rev_rev] using hk

theorem leftD_rev (s : Fin n → ℕ) (i j : Fin n) :
    leftD (fun k => s k.rev) i j = rightD s j.rev i.rev := by
  unfold leftD rightD
  refine Finset.card_bij' (fun k _ => k.rev) (fun k _ => k.rev) ?_ ?_
    (fun k _ => Fin.rev_rev _) (fun k _ => Fin.rev_rev _)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc, Fin.rev_lt_rev,
      Fin.rev_le_rev, sees_rev] at hk ⊢
    exact ⟨hk.1.symm,hk.2⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc, Fin.rev_rev, sees_rev] at hk ⊢
    have hi := Fin.val_rev i
    have hj := Fin.val_rev j
    have hl := Fin.val_rev k
    exact ⟨by omega,hk.2⟩

theorem rightD_rev (s : Fin n → ℕ) (i j : Fin n) :
    rightD (fun k => s k.rev) i j = leftD s j.rev i.rev := by
  simpa only [Fin.rev_rev] using (leftD_rev (fun k => s k.rev) j.rev i.rev).symm

theorem sum_Ioo_rev (s : Fin n → ℕ) (i j : Fin n) :
    (∑ k ∈ Finset.Ioo i j, s k.rev) = ∑ k ∈ Finset.Ioo j.rev i.rev, s k := by
  refine Finset.sum_nbij' Fin.rev Fin.rev ?_ ?_
    (fun k _ => Fin.rev_rev _) (fun k _ => Fin.rev_rev _) (fun _ _ => rfl)
  · intro k hk
    simp only [Finset.mem_Ioo, Fin.rev_lt_rev] at hk ⊢
    exact hk.symm
  · intro k hk
    simp only [Finset.mem_Ioo] at hk ⊢
    have hi := Fin.val_rev i
    have hj := Fin.val_rev j
    have hl := Fin.val_rev k
    omega

end SkylineHigh

/-! Upper hull construction using the block method of @brennanmceachran
(Left to Solve, OEIS A401614 notes dated 2026-12-12).
Move from the first maximum back to the left edge, resolving equal slopes
in favor of the more distant predecessor. The reversed skyline supplies
the other arm. -/
namespace SkylineHigh.Hull
open OMA.S_oeis_a401614 Skyline401614 Classical
variable {n : ℕ} {s : Fin n → ℕ} {p q : Fin n}

def Wall (s : Fin n → ℕ) (p : Fin n) : Prop :=
  ∀ i j : Fin n, i < p → p < j → ¬ Sees s i j

lemma closed (hq : Wall s q) (hp : Wall s p) : Closed s q p := by
  intro k qk kp r kr
  constructor
  · by_contra! h
    exact hq r k h qk (sees_symm kr)
  · by_contra! h
    exact hp k r kp h kr

lemma on_line {i j k : Fin n} (ik : i < k) (kj : k < j) (see : Sees s i j) :
    (s k : ℤ) * ((j : ℤ) - i) ≤ s i * ((j : ℤ) - k) + s j * ((k : ℤ) - i) := by
  have t := see.2 k (.inl ⟨ik,kj⟩)
  rwa [abs_of_nonneg (by omega), abs_of_nonneg (by omega), abs_of_nonneg (by omega)] at t

lemma peak (maximal : ∀ k, s k ≤ s p) (strict : ∀ k, k < p → s k < s p) :
    Wall s p := by
  intro i j ip pj see
  have a := mul_lt_mul_of_pos_right (show (s i : ℤ) < s p by exact_mod_cast strict i ip)
    (show 0 < (j : ℤ) - p by omega)
  have b := mul_le_mul_of_nonneg_right (show (s j : ℤ) ≤ s p by exact_mod_cast maximal j)
    (show 0 ≤ (p : ℤ) - i by omega)
  linarith only [a,b,on_line ip pj see]

def rise (s : Fin n → ℕ) (p k : Fin n) : ℚ :=
  (((s p : ℤ) - s k : ℤ) : ℚ) / (((p : ℤ) - k : ℤ) : ℚ)

lemma selectPred (existsLeft : ∃ i, i < p) :
    ∃ q, q < p ∧ (∀ k, k < p → rise s p q ≤ rise s p k) ∧
      ∀ k, k < q → rise s p q < rise s p k := by
  obtain ⟨i,hi⟩ := existsLeft
  let T := Finset.Iio p
  obtain ⟨r,hr,hl⟩ := T.exists_min_image (rise s p) ⟨i,Finset.mem_Iio.mpr hi⟩
  let U := T.filter fun k => rise s p k = rise s p r
  have ne : U.Nonempty := ⟨r,Finset.mem_filter.mpr ⟨hr,rfl⟩⟩
  let q := U.min' ne
  obtain ⟨mem,eq⟩ := Finset.mem_filter.mp (U.min'_mem ne)
  have qp : q < p := Finset.mem_Iio.mp mem
  change rise s p q = rise s p r at eq
  refine ⟨q,qp,fun k h => eq.trans_le (hl k (Finset.mem_Iio.mpr h)),?_⟩
  intro k h
  have kT : k ∈ T := Finset.mem_Iio.mpr (lt_trans h qp)
  rw [eq]
  exact lt_of_le_of_ne (hl k kT) fun e =>
    (not_le.mpr h) (U.min'_le k (Finset.mem_filter.mpr ⟨kT,e.symm⟩))

lemma predecessor (existsLeft : ∃ i, i < p)
    (strict : ∀ k, k < p → s k < s p) (hp : Wall s p) :
    ∃ q, q < p ∧ Sees s q p ∧ Wall s q ∧
      (∀ k, k < q → s k < s q) ∧
      ∀ k, k < q → (s p - s q) * (q.val - k.val) < (s q - s k) * (p.val - q.val) := by
  obtain ⟨q,qp,weak,strong⟩ := selectPred (s:=s) existsLeft
  have pos (k : Fin n) (hk : k < p) : 0 < (((p : ℤ) - k : ℤ) : ℚ) := by
    exact_mod_cast (show 0 < (p : ℤ) - k by omega)
  have up (k : Fin n) (kp : k ≤ p) :
      ((s k : ℤ) - s q) * ((p : ℤ) - q) ≤ ((s p : ℤ) - s q) * ((k : ℤ) - q) := by
    rcases kp.eq_or_lt with rfl|kp
    · exact le_rfl
    have a := (div_le_div_iff₀ (pos q qp) (pos k kp)).mp (weak k kp)
    have b : ((s p : ℤ) - s q) * ((p : ℤ) - k) ≤
        ((s p : ℤ) - s k) * ((p : ℤ) - q) := by exact_mod_cast a
    linarith only [b]
  have down (k : Fin n) (kq : k < q) :
      ((s p : ℤ) - s q) * ((q : ℤ) - k) < ((s q : ℤ) - s k) * ((p : ℤ) - q) := by
    have a := (div_lt_div_iff₀ (pos q qp) (pos k (lt_trans kq qp))).mp (strong k kq)
    have b : ((s p : ℤ) - s q) * ((p : ℤ) - k) <
        ((s p : ℤ) - s k) * ((p : ℤ) - q) := by exact_mod_cast a
    linarith only [b]
  have lower (k : Fin n) (kq : k < q) : s k < s q := by
    have high := strict q qp
    have a := mul_pos (show 0 < (s p : ℤ) - s q by omega) (show 0 < (q : ℤ) - k by omega)
    by_contra! kn
    have b := mul_nonpos_of_nonpos_of_nonneg (show (s q : ℤ) - s k ≤ 0 by omega)
      (show 0 ≤ (p : ℤ) - q by omega)
    exact (not_lt.mpr b) (lt_trans a (down k kq))
  refine ⟨q,qp,⟨qp.ne,?_⟩,?_,lower,?_⟩
  · intro k hk
    have hkp : k < p := by omega
    rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
    linarith only [up k hkp.le]
  · intro i j iq qj see
    by_cases pj : p < j
    · exact hp i j (lt_trans iq qp) pj see
    have a := mul_lt_mul_of_pos_right (down i iq) (show 0 < (j : ℤ) - q by omega)
    have b := mul_le_mul_of_nonneg_right (up j (le_of_not_gt pj))
      (show 0 ≤ (q : ℤ) - i by omega)
    have c := mul_le_mul_of_nonneg_right (on_line iq qj see)
      (show 0 ≤ (p : ℤ) - q by omega)
    linarith only [a,b,c]
  · intro k kq
    apply Int.ofNat_lt.mp
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (strict q qp).le,
      Nat.cast_sub (show k.val ≤ q.val from kq.le), Nat.cast_sub (lower k kq).le,
      Nat.cast_sub (show q.val ≤ p.val from qp.le)]
    exact down k kq

end SkylineHigh.Hull

namespace SkylineHigh.Hull
open OMA.S_oeis_a401614 Skyline401614 Classical
variable {n : ℕ} {s : Fin n → ℕ} {p q : Fin n}

noncomputable def left (s : Fin n → ℕ) (p : Fin n) :=
  ((Finset.Iio p).filter (fun k => Sees s p k)).card

noncomputable def right (s : Fin n → ℕ) (p : Fin n) :=
  ((Finset.Ioi p).filter (fun k => Sees s p k)).card

lemma degree (hs : Valid s) (p : Fin n) : left s p + right s p = s p := by
  unfold left right
  rw [← hs p, visibility_count, ← Finset.card_union_of_disjoint]
  · congr 1
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Iio, Finset.mem_Ioi,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_,h⟩|⟨_,h⟩) <;> exact h
    · intro h
      rcases lt_or_gt_of_ne h.1 with pk|kp
      · exact .inr ⟨pk,h⟩
      · exact .inl ⟨kp,h⟩
  · refine Finset.disjoint_left.mpr ?_
    intro k h1 h2
    simp only [Finset.mem_filter,Finset.mem_Iio,Finset.mem_Ioi] at h1 h2
    exact lt_asymm h1.1 h2.1

lemma cuts (qp : q < p) (hq : Wall s q) (hp : Wall s p) :
    leftD s q p = right s q ∧ rightD s q p = left s p := by
  constructor
  · unfold leftD right
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioi]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h =>
      ⟨⟨h.1,le_of_not_gt (fun pk => hp q k qp pk h.2)⟩,h.2⟩⟩
  · unfold rightD left
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Iio]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h =>
      ⟨⟨le_of_not_gt (fun kq => hq k p kq qp (sees_symm h.2)),h.1⟩,h.2⟩⟩

lemma left_rev (s : Fin n → ℕ) (p : Fin n) :
    left (fun i => s i.rev) p.rev = right s p := by
  unfold left right
  refine Finset.card_bij' (fun k _ => k.rev) (fun k _ => k.rev) ?_ ?_
    (fun _ _ => Fin.rev_rev _) (fun _ _ => Fin.rev_rev _)
  · intro k hk
    simp only [Finset.mem_filter,Finset.mem_Iio,Finset.mem_Ioi,sees_rev,Fin.rev_rev] at hk ⊢
    have hp := Fin.val_rev p
    have hl := Fin.val_rev k
    exact ⟨by omega,hk.2⟩
  · intro k hk
    simpa only [Finset.mem_filter,Finset.mem_Iio,Finset.mem_Ioi,Fin.rev_lt_rev,
      sees_rev,Fin.rev_rev] using hk

lemma total_rev (s : Fin n → ℕ) (p : Fin n) :
    (∑ i ∈ Finset.Iio p.rev, s i.rev) = ∑ i ∈ Finset.Ioi p, s i := by
  refine Finset.sum_nbij' Fin.rev Fin.rev ?_ ?_
    (fun _ _ => Fin.rev_rev _) (fun _ _ => Fin.rev_rev _) (fun _ _ => rfl)
  · intro k hk
    simp only [Finset.mem_Iio, Finset.mem_Ioi] at hk ⊢
    have hp := Fin.val_rev p
    have hl := Fin.val_rev k
    omega
  · intro k hk
    simpa only [Finset.mem_Iio,Finset.mem_Ioi,Fin.rev_lt_rev] using hk

lemma prefix_add (s : Fin n → ℕ) (qp : q < p) :
    (∑ i ∈ Finset.Iio p, s i) = (∑ i ∈ Finset.Iio q, s i) + s q +
      ∑ i ∈ Finset.Ioo q p, s i := by
  have u : Finset.Iio p = insert q (Finset.Iio q ∪ Finset.Ioo q p) := by
    ext k
    simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo]
    omega
  have d : Disjoint (Finset.Iio q) (Finset.Ioo q p) := by
    refine Finset.disjoint_left.mpr ?_
    intro k h1 h2
    exact lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioo.mp h2).1
  rw [u, Finset.sum_insert (by simp), Finset.sum_union d]
  omega

lemma total (s : Fin n → ℕ) (p : Fin n) :
    (∑ i, s i) = (∑ i ∈ Finset.Iio p, s i) + s p + ∑ i ∈ Finset.Ioi p, s i := by
  have u : (Finset.univ : Finset (Fin n)) = insert p (Finset.Iio p ∪ Finset.Ioi p) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_Iio, Finset.mem_insert,
      Finset.mem_union, Finset.mem_Ioi, true_iff]
    exact (lt_trichotomy k p).elim (fun h => .inr (.inl h)) (fun h => h.imp_right Or.inr)
  have d : Disjoint (Finset.Iio p) (Finset.Ioi p) := by
    refine Finset.disjoint_left.mpr ?_
    intro k h1 h2
    exact lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
  rw [u, Finset.sum_insert (by simp), Finset.sum_union d]
  omega

lemma positive (hs : Valid s) (hb : ∃ i, 9 ≤ s i) (i : Fin n) : 0 < s i := by
  by_contra! h0
  obtain ⟨j,hj⟩ := hb
  have ij : s i < s j := by omega
  have a := visible_to_higher s (fun x y => s x < s y) (fun _ _ h => h) (fun _ _ h => h.le) i
  have hit : ∃ k, Sees s i k := by
    rcases lt_trichotomy i j with e|e|e
    · obtain ⟨k,_,_,h⟩ := a.1 ⟨j,e,ij⟩
      exact ⟨k,h⟩
    · subst j
      omega
    · obtain ⟨k,_,_,h⟩ := a.2 ⟨j,e,ij⟩
      exact ⟨k,h⟩
  obtain ⟨k,hk⟩ := hit
  have hh : 0 < s i := by
    rw [← hs i,visibility_count]
    exact Finset.card_pos.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  omega

lemma arm (parts : SplitGoal) (hs : Valid s) (pos : ∀ i, 0 < s i)
    (p : Fin n) (strict : ∀ k, k < p → s k < s p) (hp : Wall s p) :
    ∃ u v δ, Arm (s p) (left s p) u v δ ∧
      ((∑ i ∈ Finset.Iio p, s i : ℕ) : ℤ) + left s p + 2*δ = 4 * p.val ∧
      ∀ a b : ℕ, 0 < b →
        (∀ k, k < p → a * (p.val-k.val) < (s p - s k) * b) → a * v < u * b := by
  induction p using WellFoundedLT.induction with
  | ind p ih =>
    by_cases start : p.val = 0
    · have h0 : Finset.Iio p = ∅ := by
        ext k
        simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false]
        omega
      have hl : left s p = 0 := by simp [left,h0]
      refine ⟨1,0,0,?_,?_,?_⟩
      · rw [hl]
        exact .point (pos p)
      · simp [h0,hl,start]
      · intro a b hb _
        simpa only [Nat.mul_zero,Nat.one_mul] using hb
    obtain ⟨q,qp,see,hq,low,high⟩ :=
      predecessor ⟨⟨0,by omega⟩,by change 0 < p.val; omega⟩ strict hp
    obtain ⟨u,v,δ,pr,eq,slope⟩ := ih q qp low hq
    obtain ⟨e,st,pay⟩ := parts hs qp see (closed hq hp)
    obtain ⟨l,r⟩ := cuts qp hq hp
    rw [l,r] at st pay
    have span : 0 < p.val-q.val := by omega
    have deg := degree hs q
    refine ⟨s p - s q,p.val-q.val,δ + 1 - e,?_,?_,?_⟩
    · exact .join pr st deg (strict q qp) span (slope _ _ span high)
    · have := prefix_add s qp
      omega
    · exact fun _ _ _ b => b q qp

end SkylineHigh.Hull

namespace SkylineHigh.Hull
open OMA.S_oeis_a401614 Skyline401614 Classical
variable {n : ℕ} {s : Fin n → ℕ}

lemma twoPeaks (hb : ∃ i, 9 ≤ s i) :
    ∃ p q : Fin n, p ≤ q ∧ s p = s q ∧ 9 ≤ s p ∧ (∀ i, s i ≤ s p) ∧
      (∀ i, i < p → s i < s p) ∧ ∀ i, q < i → s i < s q := by
  obtain ⟨i,hi⟩ := hb
  obtain ⟨r,_,hr⟩ := Finset.univ.exists_max_image s ⟨i,Finset.mem_univ _⟩
  have maxh (k : Fin n) : s k ≤ s r := hr k (Finset.mem_univ _)
  let T := Finset.univ.filter fun k => s k = s r
  have ne : T.Nonempty := ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  let p := T.min' ne
  let q := T.max' ne
  have pm : p ∈ T := T.min'_mem ne
  have qm : q ∈ T := T.max'_mem ne
  have ph : s p = s r := (Finset.mem_filter.mp pm).2
  have qh : s q = s r := (Finset.mem_filter.mp qm).2
  refine ⟨p,q,T.min'_le q qm,ph.trans qh.symm,?_,?_,?_,?_⟩
  · exact hi.trans ((maxh i).trans_eq ph.symm)
  · intro k
    exact (maxh k).trans_eq ph.symm
  · intro k kp
    rw [ph]
    exact lt_of_le_of_ne (maxh k) fun e =>
      (not_le.mpr kp) (T.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))
  · intro k qk
    rw [qh]
    exact lt_of_le_of_ne (maxh k) fun e =>
      (not_le.mpr qk) (T.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))

end SkylineHigh.Hull

namespace SkylineHigh
open OMA.S_oeis_a401614 Skyline401614 Classical Hull

theorem hull : HullGoal := by
  intro parts n s hs hb
  obtain ⟨p,q,pq,eq,h9,high,low,late⟩ := twoPeaks hb
  have hp := peak high low
  have down (i : Fin n) : s i.rev ≤ s q.rev.rev := by
    rw [Fin.rev_rev]
    exact (high i.rev).trans_eq eq
  have small (i : Fin n) (iq : i < q.rev) : s i.rev < s q.rev.rev := by
    rw [Fin.rev_rev]
    have hi := Fin.val_rev i
    have hq := Fin.val_rev q
    exact late _ (by omega)
  have hy := peak (s:=fun k => s k.rev) (p:=q.rev) down small
  have hq : Wall s q := by
    intro i j h1 h2 h
    apply hy j.rev i.rev (Fin.rev_lt_rev.mpr h2) (Fin.rev_lt_rev.mpr h1)
    rw [sees_rev,Fin.rev_rev,Fin.rev_rev]
    exact sees_symm h
  obtain ⟨u,v,δ,L,bL,_⟩ := arm parts hs (positive hs hb) p low hp
  obtain ⟨w,z,ε,R,bR,_⟩ :=
    arm parts (valid_rev hs) (fun i => positive hs hb i.rev) q.rev small hy
  change Arm (s q.rev.rev) (left (fun k => s k.rev) q.rev) w z ε at R
  rw [Fin.rev_rev,left_rev,← eq] at R
  rw [total_rev,left_rev] at bR
  refine ⟨s p,left s p,right s q,u,v,w,z,δ,ε,h9,L,R,?_⟩
  have d := Fin.val_rev q
  have t := total s q
  have all : (∑ i, (s i : ℤ)) = ((∑ i, s i : ℕ) : ℤ) := by rw [Nat.cast_sum]
  rcases pq.eq_or_lt with rfl|pq
  · have hh := degree hs p
    exact .inl ⟨hh,by omega⟩
  right
  have see := sees_low_between pq (fun k _ _ => ⟨high k,(high k).trans_eq eq⟩)
  obtain ⟨e,st,pay⟩ := parts hs pq see (closed hp hq)
  rw [← eq] at st
  obtain ⟨l,r⟩ := cuts pq hp hq
  have a := degree hs p
  have b := degree hs q
  have c := prefix_add s pq
  exact ⟨q.val-p.val,leftD s p q,rightD s p q,e,st,by omega,by omega,by omega⟩

end SkylineHigh

namespace SkylineHigh.Built

theorem basic {b : Block} (hb : Built b) :
    0 < b.m ∧ 0 < b.x ∧ 0 < b.y ∧ b.x ≤ b.a ∧ b.y ≤ b.b := by
  induction hb with
  | atom ha hb => exact ⟨Nat.zero_lt_one,Nat.zero_lt_one,Nat.zero_lt_one,ha,hb⟩
  | node _ _ _ _ l _ hu hv _ _ =>
    refine ⟨?_,?_,?_,l.leftCap,l.rightCap⟩
    · rw [l.span]
      omega
    · rw [l.degL]
      omega
    · rw [l.degR]
      omega

theorem firstPos {b : Block} (hb : Built b) (hm : 1 < b.m) :
    0 < b.i ∧ b.i < b.m ∧ 2 ≤ b.h := by
  cases hb with
  | atom _ _ => exact (lt_irrefl 1 hm).elim
  | node hu hv _ _ l _ =>
    rw [l.first,l.span,l.firstH]
    have := l.pvt
    have := hu.basic
    have := hv.basic
    omega

theorem firstOne {b : Block} (hb : Built b) (hx : b.x = 2) : b.i = 1 := by
  cases hb with
  | atom _ _ => change (1:ℕ) = 2 at hx; omega
  | node hu hv _ _ l _ =>
    rw [l.first]
    rw [l.degL] at hx
    cases hu with
    | atom _ _ => rfl
    | node h _ _ _ k _ =>
      rw [k.degL] at hx
      have := h.basic
      omega

/-- The final interior roof lies on or below the first supporting line,
and has height at least two. -/
theorem edgeSlope {b : Block} (hb : Built b) (hm : 1 < b.m) :
    2*b.i + (b.m-1)*b.a ≤ (b.m-1)*b.h + b.i*b.a := by
  induction hb with
  | atom _ _ => exact (lt_irrefl 1 hm).elim
  | @node u v p q w t r hu hv _ _ l _ _ ih _ _ =>
    have hvp := hv.basic.1
    have span : w.m - 1 = u.m + (v.m - 1) := by rw [l.span]; omega
    rw [l.first,l.left,l.firstH,span]
    by_cases h : 1 < v.m
    · have pos := (hv.firstPos h).1
      have a := Nat.mul_le_mul_right u.m (ih h)
      rw [← l.join] at a
      have c := Nat.mul_le_mul_right (v.m - 1) (l.rstrict h).le
      rw [l.left] at c
      apply le_of_mul_le_mul_left _ pos
      linarith only [a,c]
    · have h2 : 2 ≤ u.b := by
        have := hu.basic
        have := hv.basic
        have := l.pvt
        omega
      rw [show v.m-1=0 by omega,add_zero]
      have hp := Nat.mul_le_mul_left u.m h2
      linarith only [hp]

theorem mirror {b : Block} (hb : Built b) : Built b.rev := by
  cases hb with
  | atom ha hb => exact .atom hb ha
  | node hu hv hp hq l r => exact .node hp hq hu hv r l

theorem degreeBound {b : Block} (hb : Built b) : b.x ≤ b.m ∧ b.y ≤ b.m := by
  induction hb with
  | atom _ _ => exact ⟨le_rfl,le_rfl⟩
  | node _ hv _ _ l _ hu h _ _ =>
    have := l.count
    have := hv.basic
    rw [l.degL,l.degR,l.span]
    omega

end SkylineHigh.Built

/-!
For an interval with visible ends, split at the rightmost maximizer of the
slope from the left end to an interior point. The decomposition follows
@brennanmceachran's notes on A401614 (12 December 2026).
-/
namespace SkylineHigh.SplitWork
open OMA.S_oeis_a401614 Skyline401614 Classical Finset
variable {n : ℕ} {s : Fin n → ℕ} {i j p q k l : Fin n} {u v w : Block}

def slope (s : Fin n → ℕ) (a b : Fin n) : ℚ :=
  ((s b : ℚ) - s a) / ((b.val : ℚ) - a.val)

def Chord (s : Fin n → ℕ) (a b c : Fin n) : Prop :=
  (c.val-a.val) * s b ≤ (c.val-b.val) * s a + (b.val-a.val) * s c

lemma chord_cast (hi : i < p) (hj : p < j) :
    Chord s i p j ↔
    ((j.val : ℚ)-i.val)*s p ≤ (j.val-(p.val:ℚ))*s i + (p.val-(i.val:ℚ))*s j := by
  unfold Chord
  have ei : i.val ≤ p.val := hi.le
  have ej : p.val ≤ j.val := hj.le
  have eij := ei.trans ej
  have h : (j.val-i.val)*s p ≤ (j.val-p.val)*s i+(p.val-i.val)*s j ↔
      (((j.val-i.val : ℕ)*s p : ℕ) : ℚ) ≤ (((j.val-p.val)*s i+(p.val-i.val)*s j : ℕ) : ℚ) := by
    norm_cast
  rw [h]
  push_cast [Nat.cast_sub ei, Nat.cast_sub ej, Nat.cast_sub eij]
  rfl

lemma chord_iff_left (a : i < p) (b : p < j) :
    Chord s i p j ↔ slope s i p ≤ slope s i j := by
  have ap : 0 < (p.val : ℚ) - i.val := sub_pos.mpr (by exact_mod_cast a)
  have aj : 0 < (j.val : ℚ) - i.val := sub_pos.mpr (by exact_mod_cast a.trans b)
  unfold slope
  rw [div_le_div_iff₀ ap aj, chord_cast a b]
  constructor <;> intro h <;> linarith

lemma chord_iff_middle (a : i < p) (b : p < j) :
    Chord s i p j ↔ slope s i p ≤ slope s p j := by
  have ap : 0 < (p.val : ℚ) - i.val := sub_pos.mpr (by exact_mod_cast a)
  have bj : 0 < (j.val : ℚ) - p.val := sub_pos.mpr (by exact_mod_cast b)
  unfold slope
  rw [div_le_div_iff₀ ap bj, chord_cast a b]
  constructor <;> intro h <;> linarith

lemma chord_iff_right (a : i < p) (b : p < j) :
    Chord s i p j ↔ slope s i j ≤ slope s p j := by
  have aj : 0 < (j.val : ℚ) - i.val := sub_pos.mpr (by exact_mod_cast a.trans b)
  have bj : 0 < (j.val : ℚ) - p.val := sub_pos.mpr (by exact_mod_cast b)
  unfold slope
  rw [div_le_div_iff₀ aj bj, chord_cast a b]
  constructor <;> intro h <;> linarith

lemma sees_chord (h : i < j) :
    Sees s i j ↔ ∀ k, i < k → k < j → Chord s i k j := by
  have one (k : Fin n) (a : i < k) (b : k < j) :
      (s k : ℤ) * |(j.val : ℤ) - i.val| ≤
        (s i : ℤ) * |(j.val : ℤ) - k.val| + (s j : ℤ) * |(k.val : ℤ) - i.val|
       ↔ Chord s i k j := by
    rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
    have ai : i.val ≤ k.val := a.le
    have bj : k.val ≤ j.val := b.le
    rw [← Int.ofNat_sub (ai.trans bj), ← Int.ofNat_sub bj, ← Int.ofNat_sub ai]
    unfold Chord
    rw [mul_comm (s k : ℤ), mul_comm (s i : ℤ), mul_comm (s j : ℤ)]
    norm_cast
  constructor
  · exact fun v k a b => (one k a b).mp (v.2 k (.inl ⟨a,b⟩))
  · refine fun v => ⟨h.ne, fun k t => ?_⟩
    obtain ⟨a,b⟩ : i < k ∧ k < j := by omega
    exact (one k a b).mpr (v k a b)

lemma combine_sees (a : i < p) (b : p < j) (v : Sees s i p) (w : Sees s p j)
    (c : Chord s i p j) : Sees s i j := by
  apply (sees_chord (a.trans b)).mpr
  intro k ik kj
  rcases lt_trichotomy k p with kp|rfl|pk
  · apply (chord_iff_left ik kj).mpr
    exact ((chord_iff_left ik kp).mp ((sees_chord a).mp v k ik kp)).trans
      ((chord_iff_left a b).mp c)
  · exact c
  · apply (chord_iff_right ik kj).mpr
    exact ((chord_iff_right a b).mp c).trans
      ((chord_iff_right pk kj).mp ((sees_chord b).mp w k pk kj))

structure Top (s : Fin n → ℕ) (i j p : Fin n) : Prop where
  lt : i < p
  gt : p < j
  bound : ∀ k, i < k → k < j → slope s i k ≤ slope s i p
  strict : ∀ k, p < k → k < j → slope s i k < slope s i p

lemma top_exists (s : Fin n → ℕ) (h : 1 < j.val - i.val) : ∃ p, Top s i j p := by
  have ne : (Ioo i j).Nonempty := card_pos.mp (by rw [Fin.card_Ioo]; omega)
  obtain ⟨b, hb, best⟩ := (Ioo i j).exists_max_image (slope s i) ne
  let S := (Ioo i j).filter fun k => slope s i k = slope s i b
  have hS : S.Nonempty := ⟨b,mem_filter.mpr ⟨hb,rfl⟩⟩
  let p := S.max' hS
  have hp : p ∈ S := S.max'_mem hS
  obtain ⟨pij,ps⟩ := mem_filter.mp hp
  obtain ⟨ip,pj⟩ := mem_Ioo.mp pij
  refine ⟨p,ip,pj,fun k ik kj => ?_,fun k pk kj => ?_⟩
  · rw [ps]
    exact best k (mem_Ioo.mpr ⟨ik,kj⟩)
  · rw [ps]
    have pos := mem_Ioo.mpr ⟨ip.trans pk,kj⟩
    apply lt_of_le_of_ne (best k pos)
    intro eq
    exact pk.not_ge (S.le_max' k (mem_filter.mpr ⟨pos,eq⟩))

lemma Top.unique (P : Top s i j p) (Q : Top s i j k) : p = k := by
  rcases lt_trichotomy p k with a|rfl|b
  · exact False.elim ((P.strict k a Q.gt).not_ge (Q.bound p P.lt P.gt))
  · rfl
  · exact False.elim ((Q.strict p b P.gt).not_ge (P.bound k Q.lt Q.gt))

lemma Top.sees_left (P : Top s i j p) : Sees s i p := by
  exact (sees_chord P.lt).mpr fun k ik kp =>
    (chord_iff_left ik kp).mpr (P.bound k ik (kp.trans P.gt))

lemma Top.sees_right (P : Top s i j p) (vis : Sees s i j) : Sees s p j := by
  apply (sees_chord P.gt).mpr
  intro k pk kj
  have a : ¬ Chord s i p k := mt (chord_iff_left P.lt pk).mp (P.strict k pk kj).not_ge
  have b : slope s p k < slope s i p := lt_of_not_ge (mt (chord_iff_middle P.lt pk).mpr a)
  have c := (chord_iff_middle P.lt P.gt).mp
    ((sees_chord (P.lt.trans P.gt)).mp vis p P.lt P.gt)
  exact (chord_iff_left pk kj).mpr (b.le.trans c)

lemma Top.blocks (P : Top s i j p) (ik : i ≤ k) (kp : k < p)
    (pl : p < l) (lj : l < j) : ¬ Sees s k l := by
  intro v
  have a : ¬ Chord s i p l := mt (chord_iff_left P.lt pl).mp (P.strict l pl lj).not_ge
  have b : slope s p l < slope s i p := lt_of_not_ge (mt (chord_iff_middle P.lt pl).mpr a)
  have c : slope s i p ≤ slope s k p := by
    rcases ik.eq_or_lt with rfl|t
    · exact le_rfl
    · exact (chord_iff_right t kp).mp ((sees_chord P.lt).mp P.sees_left k t kp)
  exact b.not_ge (c.trans ((chord_iff_middle kp pl).mp
    ((sees_chord (kp.trans pl)).mp v p kp pl)))


lemma oo_split (a : i < p) (b : p < j) (f : Fin n → ℕ) :
    (∑ k ∈ Ioo i j, f k) =
      (∑ k ∈ Ioo i p, f k) + (∑ k ∈ Ioo p j, f k) + f p := by
  have eq : Ioo i j = insert p (Ioo i p ∪ Ioo p j) := by
    ext l
    simp only [mem_Ioo,mem_insert,mem_union]
    omega
  have dis : Disjoint (Ioo i p) (Ioo p j) := by
    simp only [disjoint_left, mem_Ioo]
    intro x hx
    omega
  rw [eq,sum_insert (by simp),sum_union dis,add_comm]

lemma oc_split (a : i ≤ p) (b : p ≤ j) (f : Fin n → ℕ) :
    (∑ k ∈ Ioc i j, f k) = (∑ k ∈ Ioc i p, f k) + (∑ k ∈ Ioc p j, f k) := by
  rw [← Ioc_union_Ioc_eq_Ioc a b]
  apply sum_union
  simp only [disjoint_left, mem_Ioc]
  intro x hx
  omega

lemma co_split (a : i ≤ p) (b : p ≤ j) (f : Fin n → ℕ) :
    (∑ k ∈ Ico i j, f k) = (∑ k ∈ Ico i p, f k) + (∑ k ∈ Ico p j, f k) := by
  rw [← Ico_union_Ico_eq_Ico a b]
  apply sum_union
  simp only [disjoint_left, mem_Ico]
  intro x hx
  omega

lemma oc_last (a : i < j) (f : Fin n → ℕ) :
    (∑ k ∈ Ioc i j, f k) = (∑ k ∈ Ioo i j, f k) + f j := by
  have eq : Ioc i j = insert j (Ioo i j) := by
    ext l
    simp only [mem_Ioc, mem_insert, mem_Ioo]
    omega
  rw [eq,sum_insert (by simp), add_comm]

lemma co_first (a : i < j) (f : Fin n → ℕ) :
    (∑ k ∈ Ico i j, f k) = (∑ k ∈ Ioo i j, f k) + f i :=
  (sum_Ioo_add_eq_sum_Ico a).symm

noncomputable def inside (s : Fin n → ℕ) (i j k : Fin n) : ℕ :=
  rightD s i k + leftD s k j
noncomputable def miss (s : Fin n → ℕ) (i j k : Fin n) : ℕ :=
  s k - inside s i j k
noncomputable def slack (s : Fin n → ℕ) (i j : Fin n) : ℕ :=
  ∑ k ∈ Ioo i j, miss s i j k

lemma inside_count (s : Fin n → ℕ) (i j k : Fin n) :
    inside s i j k = ((Ico i k ∪ Ioc k j).filter (fun t => Sees s k t)).card := by
  unfold inside rightD leftD
  simp only [card_filter]
  symm
  apply sum_union
  simp only [disjoint_left,mem_Ico,mem_Ioc]
  intro x hx
  omega

lemma inside_le (hs : Valid s) (i j k : Fin n) : inside s i j k ≤ s k := by
  rw [inside_count,← hs k,visibility_count]
  exact card_le_card (filter_subset_filter _ (subset_univ _))

lemma left_cap (hs : Valid s) (i j : Fin n) : leftD s i j ≤ s i :=
  le_trans (Nat.le_add_left _ _) (inside_le hs i j i)

lemma right_cap (hs : Valid s) (i j : Fin n) : rightD s i j ≤ s j :=
  le_trans (Nat.le_add_right _ _) (inside_le hs i j j)

lemma left_pos (v : Sees s i j) (h : i < j) : 0 < leftD s i j :=
  card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,le_rfl⟩,v⟩⟩

lemma right_pos (v : Sees s i j) (h : i < j) : 0 < rightD s i j :=
  card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,h⟩,sees_symm v⟩⟩

lemma slack_zero (hs : Valid s) (hc : Closed s i j) : slack s i j = 0 := by
  apply sum_eq_zero
  intro k hk
  obtain ⟨a,b⟩ := mem_Ioo.mp hk
  have eq : ((Ico i k ∪ Ioc k j).filter (fun t => Sees s k t)) =
      (univ.filter (fun t => Sees s k t)) := by
    ext t
    simp only [mem_filter,mem_union,mem_Ico,mem_Ioc,mem_univ,true_and]
    refine ⟨And.right,fun v => ⟨?_,v⟩⟩
    have mt := hc k a b t v
    have ne := v.1
    omega
  unfold miss
  rw [inside_count,eq,← visibility_count,hs,Nat.sub_self]

lemma slack_rev (s : Fin n → ℕ) (i j : Fin n) :
    slack (fun k => s k.rev) i j = slack s j.rev i.rev := by
  unfold slack
  rw [← sum_Ioo_rev (miss s j.rev i.rev) i j]
  apply sum_congr rfl
  intro k _
  simp only [miss,inside,rightD_rev,leftD_rev,add_comm]


lemma Top.last (P : Top s i j p) (ik : i < k) (kj : k < j)
    (v : Sees s i k) : k ≤ p := by
  by_contra! h
  exact (P.strict k h kj).not_ge
    ((chord_iff_left P.lt h).mp ((sees_chord ik).mp v p P.lt h))

def Rear (s : Fin n → ℕ) (i j p : Fin n) : Prop :=
  Top (fun k => s k.rev) j.rev i.rev p.rev

lemma rear_exists (s : Fin n → ℕ) (h : 1 < j.val - i.val) : ∃ p, Rear s i j p := by
  obtain ⟨q,H⟩ := top_exists (i:=j.rev) (j:=i.rev) (fun k => s k.rev)
    (by simp only [Fin.val_rev];omega)
  exact ⟨q.rev,by unfold Rear;rw [Fin.rev_rev];exact H⟩

lemma Rear.unique (P : Rear s i j p) (Q : Rear s i j q) : p = q := by
  simpa only [Fin.rev_rev] using congrArg Fin.rev (Top.unique P Q)

lemma Rear.lt (P : Rear s i j p) : i < p := Fin.rev_lt_rev.mp (Top.gt P)
lemma Rear.gt (P : Rear s i j p) : p < j := Fin.rev_lt_rev.mp (Top.lt P)

lemma Rear.sees (P : Rear s i j p) : Sees s j p := by
  simpa only [sees_rev, Fin.rev_rev] using Top.sees_left P

lemma Rear.first (P : Rear s i j p) (ik : i < k) (kj : k < j)
    (v : Sees s j k) : p ≤ k := by
  exact Fin.rev_le_rev.mp (Top.last P (Fin.rev_lt_rev.mpr kj) (Fin.rev_lt_rev.mpr ik)
    (by simpa only [sees_rev, Fin.rev_rev] using v))

lemma slope_rev (s : Fin n → ℕ) (i j : Fin n) :
    slope (fun k => s k.rev) j.rev i.rev = -slope s i j := by
  simp only [slope, Fin.rev_rev, Fin.val_rev]
  have hi : i.val + 1 ≤ n := i.isLt
  have hj : j.val + 1 ≤ n := j.isLt
  rw [Nat.cast_sub hi, Nat.cast_sub hj]
  push_cast
  rw [show (n : ℚ)-(i.val+1)-(n-(j.val+1))=j.val-(i.val:ℚ) by ring,
    show (s i : ℚ)-s j = -((s j:ℚ)-s i) by ring, neg_div]

lemma Rear.bound (P : Rear s i j p) (ik : i < k) (kj : k < j) :
    slope s p j ≤ slope s k j := by
  have u := Top.bound P k.rev (Fin.rev_lt_rev.mpr kj) (Fin.rev_lt_rev.mpr ik)
  rw [slope_rev,slope_rev, neg_le_neg_iff] at u
  exact u

noncomputable def reach (s : Fin n → ℕ) (i p j : Fin n) : Finset (Fin n) :=
  (Ioo i p).filter (fun k => Sees s j k)

lemma reach_lt (s : Fin n → ℕ) (ip : i < p) (j : Fin n) :
    (reach s i p j).card < p.val-i.val := by
  have cap : (reach s i p j).card ≤ (Ioo i p).card := card_le_card (filter_subset _ _)
  rw [Fin.card_Ioo] at cap
  omega

lemma no_reach (Q : Rear s i p q) (pj : p < j) (v : Sees s p j) :
    (reach s i p j).card = 0 ↔ ¬ Chord s q p j := by
  constructor
  · intro h c
    have seen := combine_sees Q.gt pj (sees_symm Q.sees) v c
    have pos := card_pos.mpr (show (reach s i p j).Nonempty from
      ⟨q,mem_filter.mpr ⟨mem_Ioo.mpr ⟨Q.lt,Q.gt⟩,sees_symm seen⟩⟩)
    omega
  · intro h
    by_contra! he
    obtain ⟨k,hk⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
    obtain ⟨hk,vk⟩ := mem_filter.mp hk
    obtain ⟨ik,kp⟩ := mem_Ioo.mp hk
    have c := (sees_chord (kp.trans pj)).mp (sees_symm vk) p kp pj
    exact h ((chord_iff_middle Q.gt pj).mpr
      ((Q.bound ik kp).trans ((chord_iff_middle kp pj).mp c)))

lemma rear_zero (P : Top s i j p) (R : Rear s i j k) (v : Sees s p j)
    (h : (reach s i p j).card = 0) : k = p := by
  have a := R.first P.lt P.gt (sees_symm v)
  apply le_antisymm a
  by_contra! hk
  have pos := card_pos.mpr (show (reach s i p j).Nonempty from
    ⟨k,mem_filter.mpr ⟨mem_Ioo.mpr ⟨R.lt,hk⟩,R.sees⟩⟩)
  omega

lemma rear_one (Q : Rear s i p q) (R : Rear s i j k) (pj : p < j)
    (v : Sees s p j) (h : (reach s i p j).card = 1) : k = q := by
  have c : Chord s q p j := by
    by_contra hc
    have := (no_reach Q pj v).mpr hc
    omega
  have vq := sees_symm (combine_sees Q.gt pj (sees_symm Q.sees) v c)
  have a := R.first Q.lt (Q.gt.trans pj) vq
  have ak : k ∈ reach s i p j :=
    mem_filter.mpr ⟨mem_Ioo.mpr ⟨R.lt,a.trans_lt Q.gt⟩,R.sees⟩
  have aq : q ∈ reach s i p j :=
    mem_filter.mpr ⟨mem_Ioo.mpr ⟨Q.lt,Q.gt⟩,vq⟩
  obtain ⟨r,hr⟩ := card_eq_one.mp h
  rw [hr,mem_singleton] at ak aq
  exact ak.trans aq.symm


/-- To the left of the pivot the sole possible new neighbor is the far end. -/
lemma Top.left_eq (P : Top s i j p) (ik : i ≤ k) (kp : k < p) :
    leftD s k j = leftD s k p + (if Sees s j k then 1 else 0) := by
  simp only [leftD,card_filter]
  rw [oc_split kp.le P.gt.le, oc_last P.gt]
  have zero : ∑ l ∈ Ioo p j, (if Sees s k l then 1 else 0) = 0 := by
    apply sum_eq_zero
    intro l hl
    obtain ⟨pl,lj⟩ := mem_Ioo.mp hl
    exact if_neg (P.blocks ik kp pl lj)
  rw [zero, zero_add]
  by_cases v : Sees s k j
  · rw [if_pos v,if_pos (sees_symm v)]
  · rw [if_neg v,if_neg (fun h => v (sees_symm h))]

lemma Top.left_new (P : Top s i j p) (v : Sees s i j) :
    leftD s i j = leftD s i p + 1 := by
  rw [P.left_eq le_rfl P.lt, if_pos (sees_symm v)]

/-- To the right of the pivot there is no new edge across it. -/
lemma Top.right_eq (P : Top s i j p) (pk : p < k) (kj : k < j) :
    rightD s i k = rightD s p k := by
  simp only [rightD,card_filter]
  rw [co_split P.lt.le pk.le]
  have zero : ∑ l ∈ Ico i p, (if Sees s k l then 1 else 0) = 0 := by
    apply sum_eq_zero
    intro l hl
    obtain ⟨il,lp⟩ := mem_Ico.mp hl
    exact if_neg (fun h => P.blocks il lp pk kj (sees_symm h))
  rw [zero, zero_add]

lemma Top.right_new (P : Top s i j p) (v : Sees s i j) :
    rightD s i j = rightD s p j + 1 + (reach s i p j).card := by
  simp only [rightD,reach,card_filter]
  rw [co_split P.lt.le P.gt.le, co_first P.lt, if_pos (sees_symm v)]
  omega

lemma Top.left_slack (P : Top s i j p) (hs : Valid s) :
    (∑ k ∈ Ioo i p, miss s i j k) + (reach s i p j).card = slack s i p := by
  unfold slack reach
  rw [card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  obtain ⟨ik,kp⟩ := mem_Ioo.mp hk
  have h := inside_le hs i j k
  unfold miss
  unfold inside at h ⊢
  rw [P.left_eq ik.le kp] at h ⊢
  omega

lemma Top.right_slack (P : Top s i j p) :
    (∑ k ∈ Ioo p j, miss s i j k) = slack s p j := by
  apply sum_congr rfl
  intro k hk
  obtain ⟨pk,kj⟩ := mem_Ioo.mp hk
  unfold miss inside
  rw [P.right_eq pk kj]

lemma Top.slack_eq (P : Top s i j p) (hs : Valid s) :
    slack s i j + (reach s i p j).card + rightD s i p + leftD s p j =
      slack s i p + slack s p j + s p := by
  have le := inside_le hs i j p
  rw [slack,oo_split P.lt P.gt,P.right_slack,← P.left_slack hs]
  unfold miss
  unfold inside at le ⊢
  omega

lemma Top.reach_bound (P : Top s i j p) (hs : Valid s) :
    (reach s i p j).card ≤ slack s i p := by
  rw [← P.left_slack hs]
  exact Nat.le_add_left _ _


/-- The complete data of a block extracted from a valid skyline. Interior
slack counts incidences to vertices outside the block, one per edge. -/
structure Fit (s : Fin n → ℕ) (i j : Fin n) (w : Block) : Prop where
  span : w.m = j.val-i.val
  a : w.a = s i
  b : w.b = s j
  x : w.x = leftD s i j
  y : w.y = rightD s i j
  d : w.d = slack s i j
  mass : (∑ k ∈ Ioo i j, s k) + leftD s i j + rightD s i j + 2 =
    4 * (j.val-i.val) + 2*w.e + slack s i j
  front : 1 < j.val-i.val → ∃ p, Top s i j p ∧ w.i = p.val-i.val ∧ w.h = s p
  back : 1 < j.val-i.val → ∃ p, Rear s i j p ∧ w.j = j.val-p.val ∧ w.k = s p

lemma rev_span (i j : Fin n) : i.rev.val-j.rev.val = j.val-i.val := by
  simp only [Fin.val_rev]
  omega

lemma Fit.rev (H : Fit s i j w) :
    Fit (fun k => s k.rev) j.rev i.rev w.rev := by
  constructor
  · rw [rev_span]; exact H.span
  · rw [Fin.rev_rev]; exact H.b
  · rw [Fin.rev_rev]; exact H.a
  · rw [leftD_rev, Fin.rev_rev, Fin.rev_rev]; exact H.y
  · rw [rightD_rev, Fin.rev_rev, Fin.rev_rev]; exact H.x
  · rw [slack_rev, Fin.rev_rev, Fin.rev_rev]; exact H.d
  · rw [sum_Ioo_rev s,leftD_rev,rightD_rev,slack_rev,rev_span,Fin.rev_rev,Fin.rev_rev]
    change (∑ k ∈ Ioo i j, s k) + rightD s i j + leftD s i j + 2 =
      4 * (j.val-i.val) + 2*w.e + slack s i j
    rw [add_right_comm _ (rightD s i j) (leftD s i j)]
    exact H.mass
  · rw [rev_span]
    intro h
    obtain ⟨p,P,eq,eq'⟩ := H.back h
    refine ⟨p.rev,P,?_,?_⟩
    · rw [rev_span];exact eq
    · rw [Fin.rev_rev];exact eq'
  · rw [rev_span]
    intro h
    obtain ⟨p,P,eq,eq'⟩ := H.front h
    refine ⟨p.rev,?_,?_,?_⟩
    · simpa only [Rear,Fin.rev_rev] using P
    · rw [rev_span];exact eq
    · rw [Fin.rev_rev];exact eq'

lemma Fit.unique (H : Fit s i j u) (K : Fit s i j v)
    (h : 1 < j.val-i.val) : u = v := by
  obtain ⟨p,P,x,y⟩ := H.front h
  obtain ⟨p',P',x',y'⟩ := K.front h
  obtain ⟨q,Q,z,t⟩ := H.back h
  obtain ⟨q',Q',z',t'⟩ := K.back h
  obtain rfl := P.unique P'
  obtain rfl := Q.unique Q'
  have ee : u.e = v.e := by
    have eq := H.mass.symm.trans K.mass
    omega
  have m := H.span.trans K.span.symm
  have a := H.a.trans K.a.symm
  have b := H.b.trans K.b.symm
  have c := H.x.trans K.x.symm
  have d := H.y.trans K.y.symm
  have e := H.d.trans K.d.symm
  have f := x.trans x'.symm
  have g := y.trans y'.symm
  have r := z.trans z'.symm
  have l := t.trans t'.symm
  cases u; cases v
  congr 1


lemma strong_right (P : Top s i j p) (U : Fit s i p u) (V : Fit s p j v)
    (h : 1 < v.m) :
    u.m * v.h + v.i * s i < (u.m + v.i) * s p := by
  obtain ⟨l,L,a,b⟩ := V.front (V.span ▸ h)
  have np : ¬ Chord s i p l := mt (chord_iff_left P.lt L.lt).mp
    (P.strict l L.lt L.gt).not_ge
  unfold Chord at np
  have hp := lt_of_not_ge np
  have ip := P.lt
  have pl := L.lt
  rw [U.span,a,b,show p.val-i.val+(l.val-p.val) = l.val-i.val by omega, add_comm]
  exact hp

lemma left_reach (P : Top s i j p) (U : Fit s i p u) (vis : Sees s p j)
    (h : 1 < u.m) :
    (reach s i p j).card = 0 ↔
      u.j * s j + (j.val-p.val) * u.k < (u.j + (j.val-p.val)) * s p := by
  obtain ⟨l,L,a,b⟩ := U.back (U.span ▸ h)
  have lp := L.gt
  have pj := P.gt
  rw [no_reach L pj vis,a,b,show p.val-l.val+(j.val-p.val) = j.val-l.val by omega,
      add_comm ((p.val-l.val) * s j)]
  exact not_le

lemma split_energy (P : Top s i j p) (U : Fit s i p u) (V : Fit s p j v)
    (hs : Valid s) (vis : Sees s i j) :
    (∑ k ∈ Ioo i j, s k) + leftD s i j + rightD s i j + 2 =
      4 * (j.val-i.val) + 2*(u.e + v.e + (reach s i p j).card) + slack s i j := by
  rw [oo_split P.lt P.gt,P.left_new vis,P.right_new vis]
  have L := U.mass
  have R := V.mass
  have C := P.slack_eq hs
  have ip := P.lt
  have pj := P.gt
  omega

lemma glue (P : Top s i j p) (R : Rear s i j q)
    (U : Fit s i p u) (V : Fit s p j v)
    (hs : Valid s) (vis : Sees s i j) :
    ∃ w t, Fit s i j w ∧ Link u v w t := by
  let t := (reach s i p j).card
  let w : Block := ⟨j.val-i.val,s i,s j,leftD s i j,rightD s i j,
    u.e + v.e + t,slack s i j,p.val-i.val,s p,j.val-q.val,s q⟩
  have ip := P.lt
  have pj := P.gt
  have visR := P.sees_right vis
  have count := reach_lt s ip j
  refine ⟨w,t,⟨rfl,rfl,rfl,rfl,rfl,rfl,split_energy P U V hs vis,
    fun _ => ⟨p,P,rfl,rfl⟩,fun _ => ⟨q,R,rfl,rfl⟩⟩,?_⟩
  constructor
  · exact U.b.trans V.a.symm
  · exact U.a.symm
  · exact V.b.symm
  · rw [U.span,V.span];dsimp [w];omega
  · exact U.span.symm
  · exact U.b.symm
  · rw [U.x];exact P.left_new vis
  · rw [V.y];exact P.right_new vis
  · rfl
  · rw [U.y,V.x,U.d,V.d,U.b];exact P.slack_eq hs
  · rw [U.y,V.x,U.b];exact inside_le hs i j p
  · rw [U.d];exact P.reach_bound hs
  · rw [U.span];exact count
  · exact left_cap hs i j
  · exact right_cap hs i j
  · rw [U.b,V.span,U.span]
    exact (sees_chord (ip.trans pj)).mp vis p ip pj
  · rw [U.b];exact strong_right P U V
  · rw [V.span,U.b];exact left_reach P U visR
  · intro h
    have e := rear_zero P R visR h
    dsimp [w]
    rw [e,V.span,U.b]
    exact ⟨rfl,rfl⟩
  · intro h
    have large : 1 < p.val-i.val := by change (reach s i p j).card = 1 at h;omega
    obtain ⟨l,L,a,b⟩ := U.back large
    have e := rear_one L R pj visR h
    have lp := L.gt
    dsimp [w]
    rw [e,a,b,V.span]
    exact ⟨by omega,rfl⟩


lemma one_span (hs : Valid s) (ord : i < j) (vis : Sees s i j)
    (len : j.val-i.val = 1) : ∃ w, Fit s i j w ∧ Built w := by
  have emp : Ioo i j = ∅ := card_eq_zero.mp (by rw [Fin.card_Ioo, len])
  have sl : slack s i j = 0 := by simp [slack,emp]
  have one : leftD s i j = 1 := by
    rw [leftD, card_filter, oc_last ord, emp, sum_empty, if_pos vis, zero_add]
  have two : rightD s i j = 1 := by
    rw [rightD, card_filter, co_first ord, emp, sum_empty, if_pos (sees_symm vis), zero_add]
  have a := (left_pos vis ord).trans_le (left_cap hs i j)
  have b := (right_pos vis ord).trans_le (right_cap hs i j)
  refine ⟨_,?_,Built.atom a b⟩
  refine ⟨len.symm,rfl,rfl,one.symm,two.symm,sl.symm,?_,?_,?_⟩
  · rw [emp,sum_empty,len,sl,one,two]
    rfl
  · intro h;omega
  · intro h;omega

def Smaller (n m : ℕ) : Prop :=
  ∀ {s : Fin n → ℕ} {i j : Fin n}, j.val-i.val < m →
    Valid s → i < j → Sees s i j → ∃ w, Fit s i j w ∧ Built w

lemma cut (hs : Valid s) (vis : Sees s i j)
    (h : 1 < j.val-i.val) (ih : Smaller n (j.val-i.val)) :
    ∃ u v w t, Built u ∧ Built v ∧ Fit s i j w ∧ Link u v w t := by
  obtain ⟨p,P⟩ := top_exists s h
  obtain ⟨q,Q⟩ := rear_exists s h
  have ip := P.lt
  have pj := P.gt
  obtain ⟨u,U,bu⟩ := ih (i:=i) (j:=p) (by omega) hs ip P.sees_left
  obtain ⟨v,V,bv⟩ := ih (i:=p) (j:=j) (by omega) hs pj (P.sees_right vis)
  obtain ⟨w,t,W,H⟩ := glue P Q U V hs vis
  exact ⟨u,v,w,t,bu,bv,W,H⟩

lemma all_fit (hs : Valid s) (ord : i < j) (vis : Sees s i j) :
    ∃ w, Fit s i j w ∧ Built w := by
  suffices general : ∀ m, Smaller n m from
    general (j.val-i.val+1) (Nat.lt_succ_self _) hs ord vis
  intro m
  induction m with
  | zero => intro s i j h;omega
  | succ m ih =>
    intro s i j len hs ord v
    by_cases small : j.val-i.val < m
    · exact ih small hs ord v
    have eq : j.val-i.val = m := by omega
    by_cases one : j.val-i.val = 1
    · exact one_span hs ord v one
    have large : 1 < j.val-i.val := by omega
    have visR : Sees (fun k => s k.rev) j.rev i.rev := by
      rw [sees_rev,Fin.rev_rev,Fin.rev_rev]
      exact sees_symm v
    obtain ⟨u,v',w,t,U,V,W,H⟩ := cut hs v large (by rw [eq];exact ih)
    obtain ⟨p,q,z,r,P,Q,Z,K⟩ := cut (valid_rev hs) visR
      (by rw [rev_span];exact large) (by rw [rev_span,eq];exact ih)
    have eq' := Z.unique W.rev (by rw [rev_span];exact large)
    rw [eq'] at K
    exact ⟨w,W,Built.node U V P Q H K⟩

end SkylineHigh.SplitWork

namespace SkylineHigh
open SplitWork

theorem splitGoal : SplitGoal := by
  intro n s hs i j ord vis hc
  obtain ⟨w,H,B⟩ := all_fit hs ord vis
  have zero := slack_zero hs hc
  refine ⟨w.e,⟨w.i,w.h,w.j,w.k,?_⟩,?_⟩
  · rw [← H.span,← H.a,← H.b,← H.x,← H.y,← zero,← H.d]
    exact B
  · simpa only [zero,Nat.add_zero] using H.mass

end SkylineHigh

namespace SkylineHigh.Cert

/-- Compress large endpoint heights at this ceiling. All tested products
on the opposite side of an inequality are bounded below the ceiling. -/
def limit : ℕ := 4096
def clip (n : ℕ) : ℕ := min n limit

structure Row where
  m : ℕ
  a : ℕ
  A : ℕ
  x : ℕ
  b : ℕ
  B : ℕ
  y : ℕ
  e : ℕ
  d : ℕ
  i : ℕ
  h : ℕ
  j : ℕ
  k : ℕ

def Row.cost (r : Row) : ℕ := r.e + r.d
def Row.rev (q : Row) : Row :=
  ⟨q.m,q.b,q.B,q.y,q.a,q.A,q.x,q.e,q.d,q.j,q.k,q.i,q.h⟩

def Row.same (r s : Row) : Bool :=
  r.m == s.m && r.x == s.x && r.y == s.y && r.e == s.e && r.d == s.d &&
    r.i == s.i && r.h == s.h && r.j == s.j && r.k == s.k

def Row.covers (r s : Row) : Bool :=
  r.same s && decide (r.a ≤ s.a) && decide (s.A ≤ r.A) &&
    decide (r.b ≤ s.b) && decide (s.B ≤ r.B)

def Row.sane (r : Row) : Bool :=
  decide (0 < r.m ∧ r.m ≤ 32 ∧ r.x ≤ 10 ∧ r.y ≤ 10 ∧
    r.i ≤ 32 ∧ r.j ≤ 32 ∧ r.h ≤ 16 ∧ r.k ≤ 16 ∧
    (1 < r.m → 0 < r.i ∧ 0 < r.j))

def Row.empty (r : Row) : Bool := decide (r.A < r.a ∨ r.B < r.b)
def noted (W : List Row) (r : Row) : Bool := r.empty || W.any (fun s => s.covers r)

def upper (n d base : ℕ) : ℕ := min base (n / d)
def lower (n d base : ℕ) : ℕ := max base ((n + d - 1) / d)

def join (r s : Row) (c t : ℕ) : Row :=
  let z := r.y + s.x + c
  let x := r.x+1
  let y := s.y+1+t
  let m := r.m+s.m
  let A := if 1 < s.m then upper ((r.m+s.i)*z - 1 - r.m*s.h) s.i r.A else r.A
  let B := if 1 < r.m ∧ t = 0 then upper ((r.j+s.m)*z-1-s.m*r.k) r.j s.B else s.B
  let b₀ := if 0 < t then lower ((r.j+s.m)*z-s.m*r.k) r.j (max s.b y) else max s.b y
  let a := lower (m*z-r.m*B) s.m (max r.a x)
  let b := lower (m*z-s.m*A) r.m b₀
  ⟨m,a,A,x,b,B,y,r.e+s.e+t,r.d+s.d+c-t,
    r.m,z,if t = 0 then s.m else s.m+r.j,if t = 0 then z else r.k⟩

def can (r s : Row) (c t : ℕ) : Bool :=
  let z := r.y+s.x+c
  decide (t < r.m ∧ t ≤ r.d ∧ r.b ≤ z ∧ z ≤ r.B ∧ s.a ≤ z ∧ z ≤ s.A)

def test1 (W : List Row) (r s : Row) (c t : ℕ) : Bool :=
  !(can r s c t) || noted W (join r s c t)

def test (W : List Row) (r s : Row) : Bool :=
  test1 W r s 0 0 && (r.d == 0 || test1 W r s 0 1) &&
    (r.cost+s.cost != 0 || test1 W r s 1 0)

def meet (r s : Row) : Row :=
  {r with a := max r.a s.a, A := min r.A s.A, b := max r.b s.b, B := min r.B s.B}

def testRev (W : List Row) (r q : Row) : Bool :=
  !(r.same q.rev) || noted W (meet r q.rev)

def grid (l k : List Row) (f : Row → Row → Bool) : Bool :=
  l.all fun a => k.all fun b => f a b

def zero : List Row := [
  ⟨1,1,limit,1,1,limit,1,0,0,0,0,0,0⟩,
  ⟨2,2,limit,2,2,limit,2,0,0,1,2,1,2⟩,
  ⟨3,2,3,2,3,limit,3,0,0,1,3,2,3⟩,
  ⟨3,3,limit,3,2,3,2,0,0,2,3,1,3⟩,
  ⟨4,2,2,2,6,limit,4,0,0,1,3,3,3⟩,
  ⟨4,3,7,3,3,7,3,0,0,2,4,2,4⟩,
  ⟨4,6,limit,4,2,2,2,0,0,3,3,1,3⟩,
  ⟨6,4,5,3,5,7,4,0,0,2,5,4,5⟩,
  ⟨6,5,7,4,4,5,3,0,0,4,5,2,5⟩,
  ⟨8,5,7,4,5,7,4,0,0,4,6,4,6⟩,
  ⟨12,7,7,4,7,7,5,0,0,4,7,8,7⟩,
  ⟨12,7,7,5,7,7,4,0,0,8,7,4,7⟩
]

def one : List Row := [
  ⟨2,2,limit,2,2,limit,2,0,1,1,3,1,3⟩,
  ⟨3,2,2,2,5,limit,3,0,1,1,3,2,3⟩,
  ⟨3,2,5,2,3,limit,3,0,1,1,4,2,4⟩,
  ⟨3,3,limit,3,2,5,2,0,1,2,4,1,4⟩,
  ⟨3,3,limit,3,3,limit,3,1,0,2,3,2,3⟩,
  ⟨3,5,limit,3,2,2,2,0,1,2,3,1,3⟩,
  ⟨4,2,4,2,4,limit,4,1,0,1,4,3,4⟩,
  ⟨4,3,5,3,3,5,3,0,1,2,4,2,4⟩,
  ⟨4,3,5,3,3,7,3,0,1,2,4,2,4⟩,
  ⟨4,3,7,3,3,5,3,0,1,2,4,2,4⟩,
  ⟨4,3,7,3,6,limit,4,1,0,2,4,3,3⟩,
  ⟨4,3,10,3,3,10,3,0,1,2,5,2,5⟩,
  ⟨4,4,5,3,4,5,3,1,0,3,4,3,4⟩,
  ⟨4,4,limit,4,2,4,2,1,0,3,4,1,4⟩,
  ⟨4,6,limit,4,3,7,3,1,0,3,3,2,4⟩,
  ⟨5,2,3,2,8,limit,5,1,0,1,4,4,4⟩,
  ⟨5,3,3,2,8,10,4,0,1,1,4,4,4⟩,
  ⟨5,3,3,3,6,9,4,0,1,2,4,3,4⟩,
  ⟨5,3,3,3,8,8,3,0,1,3,6,2,6⟩,
  ⟨5,3,6,3,4,13,4,1,0,2,5,3,5⟩,
  ⟨5,4,5,3,6,10,4,1,0,3,5,4,4⟩,
  ⟨5,4,9,4,4,9,4,1,0,3,4,3,4⟩,
  ⟨5,4,13,4,3,6,3,1,0,3,5,2,5⟩,
  ⟨5,5,5,2,5,7,4,0,1,1,5,4,5⟩,
  ⟨5,5,5,3,5,5,3,0,1,2,5,3,5⟩,
  ⟨5,5,5,3,5,5,3,0,1,3,5,2,5⟩,
  ⟨5,5,7,4,5,5,2,0,1,4,5,1,5⟩,
  ⟨5,6,9,4,3,3,3,0,1,3,4,2,4⟩,
  ⟨5,6,10,4,4,5,3,1,0,4,4,3,5⟩,
  ⟨5,8,8,3,3,3,3,0,1,2,6,3,6⟩,
  ⟨5,8,10,4,3,3,2,0,1,4,4,1,4⟩,
  ⟨5,8,limit,5,2,3,2,1,0,4,4,1,4⟩,
  ⟨6,3,3,2,9,10,5,1,0,1,4,5,4⟩,
  ⟨6,3,3,2,9,13,5,1,0,1,4,5,4⟩,
  ⟨6,3,3,3,6,11,5,1,0,2,4,4,4⟩,
  ⟨6,3,3,3,7,7,4,0,1,3,5,3,5⟩,
  ⟨6,3,3,3,9,10,4,1,0,3,6,3,6⟩,
  ⟨6,3,4,3,7,10,4,0,1,2,5,4,5⟩,
  ⟨6,3,5,3,6,16,5,1,0,2,5,4,5⟩,
  ⟨6,4,4,3,7,7,3,1,0,4,6,2,6⟩,
  ⟨6,4,4,3,7,7,4,0,1,2,5,4,5⟩,
  ⟨6,4,5,3,5,7,4,0,1,2,5,4,5⟩,
  ⟨6,4,7,4,6,7,3,0,1,4,6,2,6⟩,
  ⟨6,4,7,4,6,7,3,1,0,4,6,2,6⟩,
  ⟨6,5,5,2,5,9,5,1,0,1,5,5,5⟩,
  ⟨6,5,5,3,5,5,3,1,0,5,5,5,5⟩,
  ⟨6,5,5,3,5,5,4,0,1,2,5,4,5⟩,
  ⟨6,5,5,3,5,5,4,1,0,2,5,4,5⟩,
  ⟨6,5,5,4,5,5,3,0,1,4,5,2,5⟩,
  ⟨6,5,5,4,5,5,3,1,0,4,5,2,5⟩,
  ⟨6,5,7,4,4,5,3,0,1,4,5,2,5⟩,
  ⟨6,5,9,5,5,5,2,1,0,5,5,1,5⟩,
  ⟨6,5,10,4,5,10,4,1,0,4,5,4,5⟩,
  ⟨6,6,7,3,4,7,4,0,1,2,6,4,6⟩,
  ⟨6,6,7,3,4,7,4,1,0,2,6,4,6⟩,
  ⟨6,6,11,5,3,3,3,1,0,4,4,2,4⟩,
  ⟨6,6,16,5,3,5,3,1,0,4,5,2,5⟩,
  ⟨6,7,7,3,4,4,3,1,0,2,6,4,6⟩,
  ⟨6,7,7,4,3,3,3,0,1,3,5,3,5⟩,
  ⟨6,7,7,4,4,4,3,0,1,4,5,2,5⟩,
  ⟨6,7,10,4,3,4,3,0,1,4,5,2,5⟩,
  ⟨6,9,10,4,3,3,3,1,0,3,6,3,6⟩,
  ⟨6,9,10,5,3,3,2,1,0,5,4,1,4⟩,
  ⟨6,9,13,5,3,3,2,1,0,5,4,1,4⟩,
  ⟨7,2,3,2,10,16,6,1,0,1,4,6,4⟩,
  ⟨7,3,3,2,10,10,5,0,1,1,4,6,4⟩,
  ⟨7,3,3,3,10,10,4,0,1,3,6,4,6⟩,
  ⟨7,3,3,3,10,11,5,1,0,3,6,4,6⟩,
  ⟨7,3,4,3,8,10,5,1,0,2,5,5,5⟩,
  ⟨7,3,4,3,8,13,5,1,0,2,5,5,5⟩,
  ⟨7,4,6,4,4,7,4,0,1,3,5,4,5⟩,
  ⟨7,4,7,4,4,6,4,0,1,4,5,3,5⟩,
  ⟨7,4,7,4,6,8,4,1,0,4,6,3,6⟩,
  ⟨7,5,5,3,7,7,4,1,0,5,6,6,5⟩,
  ⟨7,5,5,4,5,5,4,1,0,5,5,5,5⟩,
  ⟨7,5,7,3,5,9,5,1,0,2,6,5,6⟩,
  ⟨7,5,9,5,5,7,3,1,0,5,6,2,6⟩,
  ⟨7,6,6,3,6,6,4,1,0,2,6,5,6⟩,
  ⟨7,6,6,4,6,6,3,1,0,5,6,2,6⟩,
  ⟨7,6,8,4,4,7,4,1,0,3,6,4,6⟩,
  ⟨7,7,7,4,5,5,3,1,0,6,5,5,6⟩,
  ⟨7,8,10,5,3,4,3,1,0,5,5,2,5⟩,
  ⟨7,8,13,5,3,4,3,1,0,5,5,2,5⟩,
  ⟨7,10,10,4,3,3,3,0,1,4,6,3,6⟩,
  ⟨7,10,10,5,3,3,2,0,1,6,4,1,4⟩,
  ⟨7,10,11,5,3,3,3,1,0,4,6,3,6⟩,
  ⟨7,10,16,6,2,3,2,1,0,6,4,1,4⟩,
  ⟨8,3,3,2,11,13,6,1,0,1,4,7,4⟩,
  ⟨8,3,3,3,11,13,5,1,0,3,6,5,6⟩,
  ⟨8,3,4,3,8,16,6,1,0,2,5,6,5⟩,
  ⟨8,4,7,4,5,9,4,0,1,4,6,4,6⟩,
  ⟨8,4,7,4,6,9,5,1,0,4,6,4,6⟩,
  ⟨8,5,5,4,7,7,4,0,1,4,6,4,6⟩,
  ⟨8,5,6,3,6,10,5,1,0,2,6,6,6⟩,
  ⟨8,5,7,4,5,7,4,0,1,4,6,4,6⟩,
  ⟨8,5,9,4,4,7,4,0,1,4,6,4,6⟩,
  ⟨8,6,7,4,6,7,4,1,0,6,6,6,6⟩,
  ⟨8,6,9,5,4,7,4,1,0,4,6,4,6⟩,
  ⟨8,6,10,5,5,6,3,1,0,6,6,2,6⟩,
  ⟨8,7,7,4,5,5,4,0,1,4,6,4,6⟩,
  ⟨8,7,7,4,7,7,4,0,1,4,7,4,7⟩,
  ⟨8,7,7,4,7,7,4,1,0,4,7,4,7⟩,
  ⟨8,8,16,6,3,4,3,1,0,6,5,2,5⟩,
  ⟨8,11,13,5,3,3,3,1,0,5,6,3,6⟩,
  ⟨8,11,13,6,3,3,2,1,0,7,4,1,4⟩,
  ⟨9,3,3,2,12,16,7,1,0,1,4,8,4⟩,
  ⟨9,3,3,3,9,9,6,1,0,3,5,6,5⟩,
  ⟨9,4,4,4,7,7,5,0,1,3,5,6,5⟩,
  ⟨9,4,4,4,7,7,5,0,1,4,5,5,5⟩,
  ⟨9,4,7,4,5,10,5,1,0,4,6,5,6⟩,
  ⟨9,5,5,4,8,8,4,1,0,6,7,3,7⟩,
  ⟨9,5,7,5,5,7,5,1,0,5,5,5,5⟩,
  ⟨9,5,10,5,4,7,4,1,0,5,6,4,6⟩,
  ⟨9,6,6,3,6,6,5,0,1,2,6,7,6⟩,
  ⟨9,6,6,3,6,7,5,0,1,2,6,7,6⟩,
  ⟨9,6,6,5,6,6,3,0,1,7,6,2,6⟩,
  ⟨9,6,7,4,7,9,5,1,0,4,7,5,7⟩,
  ⟨9,6,7,5,6,6,3,0,1,7,6,2,6⟩,
  ⟨9,7,7,3,7,7,4,1,0,2,7,7,7⟩,
  ⟨9,7,7,4,7,7,3,1,0,7,7,2,7⟩,
  ⟨9,7,7,5,4,4,4,0,1,5,5,4,5⟩,
  ⟨9,7,7,5,4,4,4,0,1,6,5,3,5⟩,
  ⟨9,7,9,5,6,7,4,1,0,5,7,4,7⟩,
  ⟨9,8,8,4,5,5,4,1,0,3,7,6,7⟩,
  ⟨9,9,9,6,3,3,3,1,0,6,5,3,5⟩,
  ⟨9,12,16,7,3,3,2,1,0,8,4,1,4⟩,
  ⟨10,4,4,4,7,7,6,1,0,4,5,6,5⟩,
  ⟨10,5,7,4,7,10,5,1,0,4,7,6,7⟩,
  ⟨10,6,6,2,6,7,6,1,0,1,6,9,6⟩,
  ⟨10,6,7,5,6,7,5,1,0,6,6,6,6⟩,
  ⟨10,6,7,6,6,6,2,1,0,9,6,1,6⟩,
  ⟨10,7,7,3,7,7,5,0,1,2,7,8,7⟩,
  ⟨10,7,7,3,7,7,5,1,0,2,7,8,7⟩,
  ⟨10,7,7,4,7,7,4,0,1,4,7,6,7⟩,
  ⟨10,7,7,4,7,7,4,0,1,6,7,4,7⟩,
  ⟨10,7,7,4,7,7,4,1,0,4,7,6,7⟩,
  ⟨10,7,7,4,7,7,4,1,0,6,7,4,7⟩,
  ⟨10,7,7,5,7,7,3,0,1,8,7,2,7⟩,
  ⟨10,7,7,5,7,7,3,1,0,8,7,2,7⟩,
  ⟨10,7,7,6,4,4,4,1,0,6,5,4,5⟩,
  ⟨10,7,10,5,5,7,4,1,0,6,7,4,7⟩,
  ⟨11,5,5,4,8,9,6,1,0,4,6,7,6⟩,
  ⟨11,7,7,3,7,7,5,1,0,2,7,9,7⟩,
  ⟨11,7,7,3,7,7,6,1,0,2,7,9,7⟩,
  ⟨11,7,7,4,7,7,5,1,0,3,7,8,7⟩,
  ⟨11,7,7,4,7,7,5,1,0,4,7,7,7⟩,
  ⟨11,7,7,4,7,8,5,1,0,4,7,7,7⟩,
  ⟨11,7,7,5,7,7,3,1,0,9,7,2,7⟩,
  ⟨11,7,7,5,7,7,4,1,0,7,7,4,7⟩,
  ⟨11,7,7,5,7,7,4,1,0,8,7,3,7⟩,
  ⟨11,7,7,6,7,7,3,1,0,9,7,2,7⟩,
  ⟨11,7,8,5,7,7,4,1,0,7,7,4,7⟩,
  ⟨11,8,9,6,5,5,4,1,0,7,6,4,6⟩,
  ⟨12,4,5,4,8,10,6,1,0,4,6,8,6⟩,
  ⟨12,6,7,4,7,9,5,0,1,4,7,8,7⟩,
  ⟨12,6,7,4,7,9,6,1,0,4,7,8,7⟩,
  ⟨12,7,7,3,7,7,6,1,0,2,7,10,7⟩,
  ⟨12,7,7,4,7,7,4,1,0,10,7,10,7⟩,
  ⟨12,7,7,4,7,7,5,0,1,4,7,8,7⟩,
  ⟨12,7,7,4,7,7,5,1,0,4,7,8,7⟩,
  ⟨12,7,7,5,7,7,4,0,1,8,7,4,7⟩,
  ⟨12,7,7,5,7,7,4,1,0,8,7,4,7⟩,
  ⟨12,7,7,5,7,7,5,1,0,4,7,8,7⟩,
  ⟨12,7,7,5,7,7,5,1,0,8,7,4,7⟩,
  ⟨12,7,7,5,7,7,5,1,0,8,7,8,7⟩,
  ⟨12,7,7,6,7,7,3,1,0,10,7,2,7⟩,
  ⟨12,7,9,5,6,7,4,0,1,8,7,4,7⟩,
  ⟨12,7,9,6,6,7,4,1,0,8,7,4,7⟩,
  ⟨12,8,10,6,4,5,4,1,0,8,6,4,6⟩,
  ⟨13,6,7,4,7,10,6,1,0,4,7,9,7⟩,
  ⟨13,7,10,6,6,7,4,1,0,9,7,4,7⟩,
  ⟨14,6,6,4,10,10,6,1,0,4,7,10,7⟩,
  ⟨14,7,7,5,7,7,5,0,1,6,7,8,7⟩,
  ⟨14,7,7,5,7,7,5,0,1,8,7,6,7⟩,
  ⟨14,7,7,5,7,7,5,1,0,6,7,8,7⟩,
  ⟨14,7,7,5,7,7,5,1,0,8,7,6,7⟩,
  ⟨14,7,7,5,7,7,5,1,0,10,7,10,7⟩,
  ⟨14,10,10,6,6,6,4,1,0,10,7,4,7⟩,
  ⟨15,6,7,5,7,8,6,1,0,8,7,7,7⟩,
  ⟨15,7,8,6,6,7,5,1,0,7,7,8,7⟩,
  ⟨18,7,7,6,7,7,6,1,0,10,7,10,7⟩
]

def front : List Row := [
  ⟨1,1,limit,1,1,limit,1,0,0,0,0,0,0⟩,
  ⟨2,2,limit,2,2,limit,2,0,0,1,2,1,2⟩,
  ⟨2,2,limit,2,2,limit,2,0,1,1,3,1,3⟩,
  ⟨3,2,2,2,5,limit,3,0,1,1,3,2,3⟩,
  ⟨3,2,3,2,3,limit,3,0,0,1,3,2,3⟩,
  ⟨3,2,5,2,3,limit,3,0,1,1,4,2,4⟩,
  ⟨3,3,limit,3,2,3,2,0,0,2,3,1,3⟩,
  ⟨3,3,limit,3,2,5,2,0,1,2,4,1,4⟩,
  ⟨3,3,limit,3,3,limit,3,1,0,2,3,2,3⟩,
  ⟨3,5,limit,3,2,2,2,0,1,2,3,1,3⟩,
  ⟨4,2,2,2,6,limit,4,0,0,1,3,3,3⟩,
  ⟨4,2,4,2,4,limit,4,1,0,1,4,3,4⟩,
  ⟨4,3,5,3,3,7,3,0,1,2,4,2,4⟩,
  ⟨4,3,5,3,4,limit,3,1,0,3,4,3,4⟩,
  ⟨4,3,7,3,3,5,3,0,1,2,4,2,4⟩,
  ⟨4,3,7,3,3,7,3,0,0,2,4,2,4⟩,
  ⟨4,3,7,3,6,limit,4,1,0,2,4,3,3⟩,
  ⟨4,3,10,3,3,10,3,0,1,2,5,2,5⟩,
  ⟨4,4,limit,4,2,4,2,1,0,3,4,1,4⟩,
  ⟨4,4,limit,4,3,limit,3,1,0,3,3,2,4⟩,
  ⟨4,6,limit,4,2,2,2,0,0,3,3,1,3⟩,
  ⟨5,2,3,2,8,limit,5,1,0,1,4,4,4⟩,
  ⟨5,3,3,2,8,10,4,0,1,1,4,4,4⟩,
  ⟨5,3,3,3,6,9,4,0,1,2,4,3,4⟩,
  ⟨5,3,3,3,8,8,3,0,1,3,6,2,6⟩,
  ⟨5,3,5,3,6,limit,4,1,0,3,5,4,4⟩,
  ⟨5,3,6,3,4,13,4,1,0,2,5,3,5⟩,
  ⟨5,4,5,4,4,limit,3,1,0,4,4,3,4⟩,
  ⟨5,4,7,4,4,limit,3,1,0,4,4,3,4⟩,
  ⟨5,4,9,4,4,limit,4,1,0,3,4,3,4⟩,
  ⟨5,4,10,4,4,limit,3,1,0,4,4,3,5⟩,
  ⟨5,4,13,4,3,6,3,1,0,3,5,2,5⟩,
  ⟨5,5,5,2,5,7,4,0,1,1,5,4,5⟩,
  ⟨5,5,5,3,5,5,3,0,1,2,5,3,5⟩,
  ⟨5,5,5,3,5,5,3,0,1,3,5,2,5⟩,
  ⟨5,5,7,4,5,5,2,0,1,4,5,1,5⟩,
  ⟨5,6,9,4,3,3,3,0,1,3,4,2,4⟩,
  ⟨5,8,8,3,3,3,3,0,1,2,6,3,6⟩,
  ⟨5,8,10,4,3,3,2,0,1,4,4,1,4⟩,
  ⟨5,8,limit,5,2,3,2,1,0,4,4,1,4⟩,
  ⟨6,3,3,2,9,10,5,1,0,1,4,5,4⟩,
  ⟨6,3,3,2,9,13,5,1,0,1,4,5,4⟩,
  ⟨6,3,3,3,6,11,5,1,0,2,4,4,4⟩,
  ⟨6,3,3,3,7,7,4,0,1,3,5,3,5⟩,
  ⟨6,3,3,3,9,10,4,1,0,3,6,3,6⟩,
  ⟨6,3,4,3,7,10,4,0,1,2,5,4,5⟩,
  ⟨6,3,5,3,6,16,5,1,0,2,5,4,5⟩,
  ⟨6,4,4,3,7,7,3,1,0,4,6,2,6⟩,
  ⟨6,4,5,3,5,7,4,0,0,2,5,4,5⟩,
  ⟨6,4,5,3,5,7,4,0,1,2,5,4,5⟩,
  ⟨6,4,5,4,6,limit,4,1,0,4,5,4,4⟩,
  ⟨6,4,7,4,6,7,3,0,1,4,6,2,6⟩,
  ⟨6,4,7,4,6,7,3,1,0,4,6,2,6⟩,
  ⟨6,4,7,4,6,limit,4,1,0,4,5,4,4⟩,
  ⟨6,4,10,4,5,limit,4,1,0,4,5,4,5⟩,
  ⟨6,5,5,2,5,9,5,1,0,1,5,5,5⟩,
  ⟨6,5,5,3,5,5,4,0,1,2,5,4,5⟩,
  ⟨6,5,5,3,5,5,4,1,0,2,5,4,5⟩,
  ⟨6,5,5,3,5,limit,3,1,0,5,5,5,5⟩,
  ⟨6,5,5,4,5,5,3,0,1,4,5,2,5⟩,
  ⟨6,5,5,4,5,5,3,1,0,4,5,2,5⟩,
  ⟨6,5,7,4,4,5,3,0,0,4,5,2,5⟩,
  ⟨6,5,7,4,4,5,3,0,1,4,5,2,5⟩,
  ⟨6,5,9,5,5,5,2,1,0,5,5,1,5⟩,
  ⟨6,6,7,3,4,7,4,0,1,2,6,4,6⟩,
  ⟨6,6,7,3,4,7,4,1,0,2,6,4,6⟩,
  ⟨6,6,11,5,3,3,3,1,0,4,4,2,4⟩,
  ⟨6,6,16,5,3,5,3,1,0,4,5,2,5⟩,
  ⟨6,7,7,3,4,4,3,1,0,2,6,4,6⟩,
  ⟨6,7,7,4,3,3,3,0,1,3,5,3,5⟩,
  ⟨6,7,10,4,3,4,3,0,1,4,5,2,5⟩,
  ⟨6,8,10,5,3,limit,3,1,0,5,3,2,4⟩,
  ⟨6,9,10,4,3,3,3,1,0,3,6,3,6⟩,
  ⟨6,9,10,5,3,3,2,1,0,5,4,1,4⟩,
  ⟨6,9,13,5,3,3,2,1,0,5,4,1,4⟩,
  ⟨7,2,3,2,10,16,6,1,0,1,4,6,4⟩,
  ⟨7,3,3,2,10,10,5,0,1,1,4,6,4⟩,
  ⟨7,3,3,3,10,10,4,0,1,3,6,4,6⟩,
  ⟨7,3,3,3,10,11,5,1,0,3,6,4,6⟩,
  ⟨7,3,4,3,8,10,5,1,0,2,5,5,5⟩,
  ⟨7,3,4,3,8,13,5,1,0,2,5,5,5⟩,
  ⟨7,4,5,4,5,limit,3,1,0,6,5,5,5⟩,
  ⟨7,4,6,4,4,7,4,0,1,3,5,4,5⟩,
  ⟨7,4,7,4,4,6,4,0,1,4,5,3,5⟩,
  ⟨7,4,7,4,6,8,4,1,0,4,6,3,6⟩,
  ⟨7,5,5,3,7,limit,4,1,0,5,6,6,5⟩,
  ⟨7,5,5,4,5,limit,3,1,0,6,5,5,5⟩,
  ⟨7,5,5,4,5,limit,4,1,0,5,5,4,5⟩,
  ⟨7,5,5,4,5,limit,4,1,0,5,5,5,5⟩,
  ⟨7,5,7,3,5,9,5,1,0,2,6,5,6⟩,
  ⟨7,5,7,5,4,limit,3,1,0,6,4,3,5⟩,
  ⟨7,5,9,5,5,7,3,1,0,5,6,2,6⟩,
  ⟨7,6,6,3,6,6,4,1,0,2,6,5,6⟩,
  ⟨7,6,6,4,6,6,3,1,0,5,6,2,6⟩,
  ⟨7,6,7,4,5,limit,3,1,0,6,5,5,6⟩,
  ⟨7,6,8,4,4,7,4,1,0,3,6,4,6⟩,
  ⟨7,7,7,5,4,limit,3,1,0,6,4,3,5⟩,
  ⟨7,7,10,5,4,limit,3,1,0,6,4,3,5⟩,
  ⟨7,8,10,5,3,4,3,1,0,5,5,2,5⟩,
  ⟨7,8,13,5,3,4,3,1,0,5,5,2,5⟩,
  ⟨7,10,10,4,3,3,3,0,1,4,6,3,6⟩,
  ⟨7,10,10,5,3,3,2,0,1,6,4,1,4⟩,
  ⟨7,10,11,5,3,3,3,1,0,4,6,3,6⟩,
  ⟨7,10,16,6,2,3,2,1,0,6,4,1,4⟩,
  ⟨8,3,3,2,11,13,6,1,0,1,4,7,4⟩,
  ⟨8,3,3,3,11,13,5,1,0,3,6,5,6⟩,
  ⟨8,3,4,3,8,16,6,1,0,2,5,6,5⟩,
  ⟨8,4,5,4,7,limit,4,1,0,6,6,6,5⟩,
  ⟨8,4,7,4,5,9,4,0,1,4,6,4,6⟩,
  ⟨8,4,7,4,6,9,5,1,0,4,6,4,6⟩,
  ⟨8,5,5,4,7,7,4,0,1,4,6,4,6⟩,
  ⟨8,5,5,5,5,limit,4,1,0,6,5,4,5⟩,
  ⟨8,5,6,3,6,10,5,1,0,2,6,6,6⟩,
  ⟨8,5,6,5,5,limit,3,1,0,7,5,5,5⟩,
  ⟨8,5,7,4,5,7,4,0,0,4,6,4,6⟩,
  ⟨8,5,7,5,5,limit,3,1,0,7,5,4,5⟩,
  ⟨8,5,7,5,5,limit,4,1,0,6,5,4,5⟩,
  ⟨8,5,9,4,4,7,4,0,1,4,6,4,6⟩,
  ⟨8,6,7,4,6,limit,4,1,0,6,6,6,6⟩,
  ⟨8,6,9,5,4,7,4,1,0,4,6,4,6⟩,
  ⟨8,6,10,5,5,6,3,1,0,6,6,2,6⟩,
  ⟨8,7,7,4,5,5,4,0,1,4,6,4,6⟩,
  ⟨8,7,7,4,7,7,4,0,1,4,7,4,7⟩,
  ⟨8,7,7,4,7,7,4,1,0,4,7,4,7⟩,
  ⟨8,8,16,6,3,4,3,1,0,6,5,2,5⟩,
  ⟨8,10,10,6,3,limit,3,1,0,7,3,2,4⟩,
  ⟨8,11,13,5,3,3,3,1,0,5,6,3,6⟩,
  ⟨8,11,13,6,3,3,2,1,0,7,4,1,4⟩,
  ⟨9,3,3,2,12,16,7,1,0,1,4,8,4⟩,
  ⟨9,3,3,3,9,9,6,1,0,3,5,6,5⟩,
  ⟨9,4,4,4,7,7,5,0,1,3,5,6,5⟩,
  ⟨9,4,4,4,7,7,5,0,1,4,5,5,5⟩,
  ⟨9,4,7,4,5,10,5,1,0,4,6,5,6⟩,
  ⟨9,5,5,4,8,8,4,1,0,6,7,3,7⟩,
  ⟨9,5,6,5,7,limit,4,1,0,7,6,6,5⟩,
  ⟨9,5,7,5,5,7,5,1,0,5,5,5,5⟩,
  ⟨9,5,7,5,5,limit,3,1,0,8,5,5,6⟩,
  ⟨9,5,7,5,7,limit,4,1,0,7,6,5,5⟩,
  ⟨9,5,9,5,5,limit,3,1,0,8,5,5,6⟩,
  ⟨9,5,10,5,4,7,4,1,0,5,6,4,6⟩,
  ⟨9,6,6,3,6,6,5,0,1,2,6,7,6⟩,
  ⟨9,6,6,3,6,7,5,0,1,2,6,7,6⟩,
  ⟨9,6,6,5,6,6,3,0,1,7,6,2,6⟩,
  ⟨9,6,7,4,7,9,5,1,0,4,7,5,7⟩,
  ⟨9,6,7,5,6,6,3,0,1,7,6,2,6⟩,
  ⟨9,7,7,3,7,7,4,1,0,2,7,7,7⟩,
  ⟨9,7,7,4,7,7,3,1,0,7,7,2,7⟩,
  ⟨9,7,7,5,4,4,4,0,1,5,5,4,5⟩,
  ⟨9,7,7,5,4,4,4,0,1,6,5,3,5⟩,
  ⟨9,7,7,5,5,limit,3,1,0,8,5,5,6⟩,
  ⟨9,7,9,5,6,7,4,1,0,5,7,4,7⟩,
  ⟨9,8,8,4,5,5,4,1,0,3,7,6,7⟩,
  ⟨9,9,9,6,3,3,3,1,0,6,5,3,5⟩,
  ⟨9,12,16,7,3,3,2,1,0,8,4,1,4⟩,
  ⟨10,4,4,4,7,7,6,1,0,4,5,6,5⟩,
  ⟨10,5,7,4,7,10,5,1,0,4,7,6,7⟩,
  ⟨10,5,7,5,6,7,5,1,0,6,6,6,6⟩,
  ⟨10,5,7,5,6,limit,4,1,0,8,6,6,6⟩,
  ⟨10,5,9,5,6,limit,4,1,0,8,6,6,6⟩,
  ⟨10,6,6,2,6,7,6,1,0,1,6,9,6⟩,
  ⟨10,6,6,4,6,limit,3,1,0,9,6,8,6⟩,
  ⟨10,6,7,6,6,6,2,1,0,9,6,1,6⟩,
  ⟨10,7,7,3,7,7,5,0,1,2,7,8,7⟩,
  ⟨10,7,7,3,7,7,5,1,0,2,7,8,7⟩,
  ⟨10,7,7,4,7,7,4,0,1,4,7,6,7⟩,
  ⟨10,7,7,4,7,7,4,0,1,6,7,4,7⟩,
  ⟨10,7,7,4,7,7,4,1,0,4,7,6,7⟩,
  ⟨10,7,7,4,7,7,4,1,0,6,7,4,7⟩,
  ⟨10,7,7,5,7,7,3,0,1,8,7,2,7⟩,
  ⟨10,7,7,5,7,7,3,1,0,8,7,2,7⟩,
  ⟨10,7,7,6,4,4,4,1,0,6,5,4,5⟩,
  ⟨10,7,10,5,5,7,4,1,0,6,7,4,7⟩,
  ⟨11,5,5,4,8,9,6,1,0,4,6,7,6⟩,
  ⟨11,6,6,4,8,limit,4,1,0,9,7,9,6⟩,
  ⟨11,7,7,3,7,7,5,1,0,2,7,9,7⟩,
  ⟨11,7,7,3,7,7,6,1,0,2,7,9,7⟩,
  ⟨11,7,7,4,7,7,5,1,0,3,7,8,7⟩,
  ⟨11,7,7,4,7,7,5,1,0,4,7,7,7⟩,
  ⟨11,7,7,4,7,8,5,1,0,4,7,7,7⟩,
  ⟨11,7,7,5,7,7,3,1,0,9,7,2,7⟩,
  ⟨11,7,7,5,7,7,4,1,0,7,7,4,7⟩,
  ⟨11,7,7,5,7,7,4,1,0,8,7,3,7⟩,
  ⟨11,7,7,6,7,7,3,1,0,9,7,2,7⟩,
  ⟨11,7,8,5,7,7,4,1,0,7,7,4,7⟩,
  ⟨11,8,9,6,5,5,4,1,0,7,6,4,6⟩,
  ⟨12,4,5,4,8,10,6,1,0,4,6,8,6⟩,
  ⟨12,6,7,4,7,9,5,0,1,4,7,8,7⟩,
  ⟨12,6,7,4,7,9,6,1,0,4,7,8,7⟩,
  ⟨12,7,7,3,7,7,6,1,0,2,7,10,7⟩,
  ⟨12,7,7,4,7,7,5,0,0,4,7,8,7⟩,
  ⟨12,7,7,4,7,7,5,0,1,4,7,8,7⟩,
  ⟨12,7,7,4,7,7,5,1,0,4,7,8,7⟩,
  ⟨12,7,7,4,7,limit,4,1,0,10,7,10,7⟩,
  ⟨12,7,7,5,7,7,4,0,0,8,7,4,7⟩,
  ⟨12,7,7,5,7,7,4,0,1,8,7,4,7⟩,
  ⟨12,7,7,5,7,7,4,1,0,8,7,4,7⟩,
  ⟨12,7,7,5,7,7,5,1,0,4,7,8,7⟩,
  ⟨12,7,7,5,7,7,5,1,0,8,7,4,7⟩,
  ⟨12,7,7,5,7,7,5,1,0,8,7,8,7⟩,
  ⟨12,7,7,6,7,7,3,1,0,10,7,2,7⟩,
  ⟨12,7,9,5,6,7,4,0,1,8,7,4,7⟩,
  ⟨12,7,9,6,6,7,4,1,0,8,7,4,7⟩,
  ⟨12,8,10,6,4,5,4,1,0,8,6,4,6⟩,
  ⟨13,6,6,6,6,7,5,1,0,9,6,6,6⟩,
  ⟨13,6,7,4,7,10,6,1,0,4,7,9,7⟩,
  ⟨13,6,7,6,6,7,5,1,0,9,6,6,6⟩,
  ⟨13,7,10,6,6,7,4,1,0,9,7,4,7⟩,
  ⟨14,6,6,4,10,10,6,1,0,4,7,10,7⟩,
  ⟨14,6,7,5,7,limit,4,1,0,12,7,10,7⟩,
  ⟨14,7,7,5,7,7,5,0,1,6,7,8,7⟩,
  ⟨14,7,7,5,7,7,5,0,1,8,7,6,7⟩,
  ⟨14,7,7,5,7,7,5,1,0,6,7,8,7⟩,
  ⟨14,7,7,5,7,7,5,1,0,8,7,6,7⟩,
  ⟨14,7,7,5,7,7,5,1,0,10,7,8,7⟩,
  ⟨14,7,7,5,7,7,5,1,0,10,7,10,7⟩,
  ⟨14,7,7,5,7,limit,4,1,0,12,7,10,7⟩,
  ⟨14,7,9,6,6,limit,4,1,0,12,6,6,7⟩,
  ⟨14,10,10,6,6,6,4,1,0,10,7,4,7⟩,
  ⟨15,6,7,5,7,8,6,1,0,8,7,7,7⟩,
  ⟨15,7,8,6,6,7,5,1,0,7,7,8,7⟩,
  ⟨16,7,7,6,7,7,5,1,0,12,7,8,7⟩,
  ⟨16,7,7,6,7,limit,4,1,0,14,7,8,7⟩,
  ⟨16,7,7,6,7,limit,4,1,0,14,7,10,7⟩,
  ⟨16,7,9,6,7,7,5,1,0,12,7,8,7⟩,
  ⟨18,7,7,6,7,7,6,1,0,10,7,10,7⟩
]

def accepted := zero ++ one
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem testA : accepted.all Row.sane = true ∧
    zero.all (fun z => z.cost == 0) = true ∧
    one.all (fun z => z.cost == 1) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem testB : grid zero zero (test front) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem testC : grid zero one (test front) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem testD : grid one zero (test front) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem testE : grid front front (testRev accepted) = true := by decide +kernel

end SkylineHigh.Cert

namespace SkylineHigh.Cert

structure Fits (r : Row) (u : Block) : Prop where
  m : u.m = r.m
  x : u.x = r.x
  y : u.y = r.y
  e : u.e = r.e
  d : u.d = r.d
  i : u.i = r.i
  h : u.h = r.h
  j : u.j = r.j
  k : u.k = r.k
  la : r.a ≤ clip u.a
  ua : clip u.a ≤ r.A
  lb : r.b ≤ clip u.b
  ub : clip u.b ≤ r.B

def Listed (W : List Row) (u : Block) : Prop :=
  ∃ r ∈ W, Fits r u

theorem Fits.rev {r u} (hr : Fits r u) : Fits r.rev u.rev :=
  ⟨hr.m,hr.y,hr.x,hr.e,hr.d,hr.j,hr.k,hr.i,hr.h,hr.lb,hr.ub,hr.la,hr.ua⟩

theorem Fits.safe {u r s} (h : Fits r u) (h' : s.covers r = true) : Fits s u := by
  simp only [Row.covers, Row.same, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
  rcases h' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨m,x⟩,y⟩,e⟩,d⟩,i⟩,a⟩,j⟩,b⟩,la⟩,ua⟩,lb⟩,ub⟩
  exact ⟨h.m.trans m.symm,h.x.trans x.symm,h.y.trans y.symm,h.e.trans e.symm,
    h.d.trans d.symm,h.i.trans i.symm,h.h.trans a.symm,h.j.trans j.symm,h.k.trans b.symm,
    la.trans h.la,h.ua.trans ua,lb.trans h.lb,h.ub.trans ub⟩

theorem Fits.noted {W r u} (hr : Fits r u) (h : noted W r = true) : Listed W u := by
  have he : r.empty = false := by
    simp only [Row.empty, decide_eq_false_iff_not]
    exact not_or.mpr ⟨not_lt.mpr (hr.la.trans hr.ua),not_lt.mpr (hr.lb.trans hr.ub)⟩
  rw [SkylineHigh.Cert.noted, he, Bool.false_or] at h
  obtain ⟨s,hs,t⟩ := List.any_eq_true.mp h
  exact ⟨s,hs,hr.safe t⟩

theorem fit_intersection {u r s W} (a : Fits r u) (b : Fits s u.rev)
    (h : testRev W r s = true) : Listed W u := by
  have b' : Fits s.rev u := b.rev
  have sm : r.same s.rev = true := by
    simp only [Row.same, Bool.and_eq_true, beq_iff_eq, ← a.m, ← a.x, ← a.y, ← a.e,
      ← a.d, ← a.i, ← a.h, ← a.j, ← a.k, b'.m,b'.x,b'.y,b'.e,b'.d,b'.i,b'.h,b'.j,b'.k,
      and_self]
  have i : Fits (meet r s.rev) u := ⟨a.m,a.x,a.y,a.e,a.d,a.i,a.h,a.j,a.k,
    max_le a.la b'.la,le_min a.ua b'.ua,max_le a.lb b'.lb,le_min a.ub b'.ub⟩
  apply i.noted
  simpa only [testRev,sm,Bool.not_true,Bool.false_or] using h

theorem lower_le {n d a t} (hd : 0 < d) (ha : a ≤ t) (ht : n ≤ d*t) :
    lower n d a ≤ t := by
  refine max_le ha ?_
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hd).mpr
  rw [Nat.succ_mul, Nat.mul_comm t d]
  omega

theorem le_upper {n d a t} (hd : 0 < d) (ha : t ≤ a) (ht : d*t ≤ n) :
    t ≤ upper n d a := by
  refine le_min ha ((Nat.le_div_iff_mul_le hd).mpr ?_)
  rwa [Nat.mul_comm]

theorem capped_ge {h a} (hh : h ≤ limit) (ha : h ≤ a) : h ≤ clip a :=
  le_min ha hh

theorem bounded_prod {x a h} (xh : x ≤ 64) (ah : a ≤ 64) (h' : h ≤ x*a) :
    h ≤ limit := by exact h'.trans (Nat.mul_le_mul xh ah)

theorem capped_bound {h x a v} (hh : h ≤ limit) (xp : 0 < x) (ha : h ≤ x*a+v) :
    h ≤ x * clip a + v := by
  by_cases ca : a ≤ limit
  · rwa [clip,min_eq_left ca]
  rw [clip,min_eq_right (by omega)]
  exact hh.trans ((Nat.le_mul_of_pos_left _ xp).trans (Nat.le_add_right _ _))

def Catalog : Prop :=
  ∀ {u : Block}, Built u → u.e + u.d ≤ 1 → Listed accepted u

def Dangerous : Prop :=
  ∀ {u : Block}, Built u → u.e = 2 → u.d = 0 → u.a = 7 → 9 ≤ u.b →
    u.x = 3 → 7 ≤ u.y → 8 * (u.b - 7) < u.m → False

end SkylineHigh.Cert

namespace SkylineHigh.Cert

theorem cap_uppers {r s : Row} {h a b t : ℕ}
    (rj : 1 < r.m → 0 < r.j) (si : 1 < s.m → 0 < s.i)
    (al : clip a ≤ r.A) (br : clip b ≤ s.B)
    (l : 1 < s.m → r.m * s.h + s.i * a < (r.m+s.i)*h)
    (g : 1 < r.m → t = 0 → r.j*b + s.m*r.k < (r.j+s.m)*h) :
    clip a ≤ (if 1 < s.m then upper ((r.m+s.i)*h - 1 - r.m*s.h) s.i r.A else r.A) ∧
    clip b ≤ (if 1 < r.m ∧ t = 0 then upper ((r.j+s.m)*h-1-s.m*r.k) r.j s.B else s.B) := by
  constructor
  · split
    next m =>
      apply le_upper (si m) al
      have sub := Nat.mul_le_mul_left s.i (show clip a ≤ a from min_le_left _ _)
      specialize l m
      omega
    exact al
  · split
    next ht =>
      apply le_upper (rj ht.1) br
      have sub := Nat.mul_le_mul_left r.j (show clip b ≤ b from min_le_left _ _)
      specialize g ht.1 ht.2
      omega
    exact br

theorem cap_lowers {r s : Row} {h a b A B t : ℕ}
    (rm : 0 < r.m) (sm : 0 < s.m)
    (rj : 1 < r.m → 0 < r.j)
    (ax : r.x+1 ≤ clip a) (by' : s.y+1+t ≤ clip b)
    (al : r.a ≤ clip a) (br : s.b ≤ clip b)
    (au : clip a ≤ A) (bu : clip b ≤ B)
    (bound : (r.m+s.m)*h ≤ limit) (bd : (r.j+s.m)*h ≤ limit)
    (count : t < r.m)
    (chord : (r.m+s.m)*h ≤ s.m*a + r.m*b)
    (far : 0 < t → (r.j+s.m)*h ≤ r.j*b+s.m*r.k) :
    lower ((r.m+s.m)*h-r.m*B) s.m (max r.a (r.x+1)) ≤ clip a ∧
    lower ((r.m+s.m)*h-s.m*A) r.m
      (if 0 < t then lower ((r.j+s.m)*h-s.m*r.k) r.j (max s.b (s.y+1+t))
       else max s.b (s.y+1+t)) ≤ clip b := by
  have z := capped_bound bound sm chord
  rw [Nat.add_comm (s.m*clip a)] at z
  have w := capped_bound bound rm z
  have w' := w.trans (Nat.add_le_add (Nat.mul_le_mul_left _ bu) (Nat.mul_le_mul_left _ au))
  constructor
  · exact lower_le sm (max_le al ax) (by have h' := Nat.mul_le_mul_left r.m bu; omega)
  · apply lower_le rm
    · split
      next ht =>
        have h' := capped_bound bd (rj (by omega)) (far ht)
        exact lower_le (rj (by omega)) (max_le br by') (by omega)
      exact max_le br by'
    have h' := Nat.mul_le_mul_left s.m au
    omega

theorem fit_join {u v w : Block} {r s : Row} {c t : ℕ}
    (hr : Fits r u) (hs : Fits s v) (L : Link u v w t)
    (ar : r.sane = true) (as' : s.sane = true)
    (c1 : c ≤ 2) (t1 : t ≤ 1) (hc : u.b = r.y + s.x + c) :
    can r s c t = true ∧ Fits (join r s c t) w := by
  simp only [Row.sane, decide_eq_true_eq] at ar as'
  obtain ⟨rm,rm',rx,ry,ri,rj,rh,rk,rt⟩ := ar
  obtain ⟨sm,sm',sx,sy,si,sj,sh,sk,st⟩ := as'
  let h := r.y + s.x + c
  change u.b = h at hc
  have hb : v.a = h := L.join.symm.trans hc
  have hd : h ≤ 64 := by unfold h; omega
  have hclip : clip h = h := min_eq_left (by unfold limit;omega)
  have cnt := L.count
  rw [hr.m] at cnt
  constructor
  · have u1 := hr.lb
    have u2 := hr.ub
    have v1 := hs.la
    have v2 := hs.ua
    rw [hc,hclip] at u1 u2
    rw [hb,hclip] at v1 v2
    exact decide_eq_true ⟨cnt,L.missing.trans hr.d.le,u1,u2,v1,v2⟩
  have span := L.span
  rw [hr.m,hs.m] at span
  have degL := L.degL
  have degR := L.degR
  rw [hr.x] at degL
  rw [hs.y] at degR
  have extra := L.extra
  rw [hr.e,hs.e] at extra
  have slack : w.d = r.d + s.d + c - t := by
    have q := L.cost
    rw [hr.d,hs.d,hr.y,hs.x,hc] at q
    unfold h at q
    omega
  have uM := hr.ua
  have vM := hs.ub
  have um := hr.la
  have vm := hs.lb
  rw [← L.left] at uM um
  rw [← L.right] at vM vm
  have fst : 1 < s.m → r.m * s.h + s.i * w.a < (r.m+s.i)*h := by
    simpa only [hs.m,hr.m,hs.h,hs.i,hc] using L.rstrict
  have snd : 1 < r.m → (t = 0 ↔ r.j*w.b+s.m*r.k < (r.j+s.m)*h) := by
    simpa only [hr.m,hr.j,hs.m,hr.k,hc] using L.far
  have ax : r.x+1 ≤ clip w.a :=
    capped_ge (by unfold limit;omega) (degL.ge.trans L.leftCap)
  have by' : s.y+1+t ≤ clip w.b :=
    capped_ge (by unfold limit;omega) (degR.ge.trans L.rightCap)
  have rq : 1 < r.m → 0 < r.j := fun p => (rt p).2
  have sq : 1 < s.m → 0 < s.i := fun p => (st p).1
  have ab := cap_uppers rq sq uM vM fst (fun g => (snd g).mp)
  have chord := L.chord
  rw [span,hc,hr.m,hs.m] at chord
  have tail : 0 < t → (r.j+s.m)*h ≤ r.j*w.b+s.m*r.k := by
    intro ht
    exact not_lt.mp (fun lt => ht.ne' ((snd (by omega)).mpr lt))
  have lo := cap_lowers rm sm rq ax by' um vm ab.1 ab.2
    (bounded_prod (by omega) hd le_rfl) (bounded_prod (by omega) hd le_rfl) cnt chord tail
  refine ⟨span,degL,degR,extra,slack,L.first.trans hr.m,L.firstH.trans hc,?_,?_,
    lo.1,ab.1,lo.2,ab.2⟩
  · change w.j = if t = 0 then s.m else s.m+r.j
    split
    next t0 => exact (L.right0 t0).1.trans hs.m
    next nt =>
      rw [(L.right1 (by omega)).1,hs.m,hr.j]
  · change w.k = if t = 0 then h else r.k
    split
    next t0 => exact (L.right0 t0).2.trans hc
    next nt => exact (L.right1 (by omega)).2.trans hr.k


theorem grid_pass {a b : List Row} {f : Row → Row → Bool} {r s : Row}
    (g : grid a b f = true) (hr : r ∈ a) (hs : s ∈ b) : f r s = true :=
  List.all_eq_true.mp (List.all_eq_true.mp g _ hr) _ hs

theorem checked {r s : Row} (ar : r ∈ accepted) (as' : s ∈ accepted)
    (cost : r.cost+s.cost ≤ 1) : test front r s = true := by
  rcases List.mem_append.mp ar with r0|r1 <;>
    rcases List.mem_append.mp as' with s0|s1
  · exact grid_pass testB r0 s0
  · exact grid_pass testC r0 s1
  · exact grid_pass testD r1 s0
  have cr : r.cost = 1 := by simpa using List.all_eq_true.mp testA.2.2 r r1
  have cs : s.cost = 1 := by simpa using List.all_eq_true.mp testA.2.2 s s1
  omega

theorem test_parts {r s : Row} {c t : ℕ} (ht : test front r s = true)
    (hc : r.cost + s.cost + c ≤ 1) (hh : t ≤ r.d) :
    test1 front r s c t = true := by
  simp only [test, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at ht
  rcases ht with ⟨⟨aa,ab⟩,ac⟩
  unfold Row.cost at hc ac
  by_cases zc : c = 0
  · subst c
    by_cases zt : t = 0
    · subst t; exact aa
    obtain rfl : t = 1 := by omega
    exact ab.resolve_left (by omega)
  obtain rfl : c = 1 := by omega
  obtain rfl : t = 0 := by omega
  exact ac.resolve_left (by omega)

theorem push {u v w : Block} {t : ℕ} (L : Link u v w t)
    (ih1 : u.e+u.d ≤ 1 → Listed accepted u)
    (ih2 : v.e+v.d ≤ 1 → Listed accepted v)
    (budget : w.e+w.d ≤ 1) : Listed front w := by
  let c := u.b - (u.y + v.x)
  have eq : u.b = u.y + v.x + c := (Nat.add_sub_of_le L.pvt).symm
  have cp : u.e+u.d+(v.e+v.d)+c ≤ 1 := by
    have := L.cost
    rw [L.extra] at budget
    omega
  obtain ⟨r,ar,fr⟩ := ih1 (by omega)
  obtain ⟨s,as',fs⟩ := ih2 (by omega)
  have asane := List.all_eq_true.mp testA.1 r ar
  have bsane := List.all_eq_true.mp testA.1 s as'
  have cf : r.cost + s.cost + c ≤ 1 := by
    unfold Row.cost
    rwa [←fr.e,←fr.d,←fs.e,←fs.d]
  have tf : t ≤ r.d := L.missing.trans fr.d.le
  have testOK := test_parts (checked ar as' (by omega)) cf tf
  have ht : t ≤ 1 := L.missing.trans (by omega)
  obtain ⟨allowed,fits⟩ := fit_join fr fs L asane bsane (show c ≤ 2 by omega) ht
    (by rwa [←fr.y,←fs.x])
  exact fits.noted (by simpa only [test1,allowed,Bool.not_true,Bool.false_or] using testOK)

theorem catalog : Catalog := by
  intro w hw
  induction hw with
  | @atom a b ap bp =>
    intro _
    refine ⟨⟨1,1,limit,1,1,limit,1,0,0,0,0,0,0⟩,?_,?_⟩
    · exact List.mem_append_left _ List.mem_cons_self
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      capped_ge (by decide) ap,min_le_right _ _,capped_ge (by decide) bp,min_le_right _ _⟩
  | @node u v p q w t r _ _ _ _ l g u1 v1 p1 q1 =>
    intro h
    obtain ⟨a,af,fa⟩ := push l u1 v1 h
    obtain ⟨b,bf,fb⟩ := push g p1 q1 h
    exact fit_intersection fa fb (grid_pass testE af bf)

end SkylineHigh.Cert

namespace SkylineHigh.Cert.Risk
variable {u v w : Block} {t : ℕ}

/-- Uniform consequences of the low cost catalogue, at the heights used
by the two successive cuts. -/
def testRisk (r : Row) : Bool :=
  decide (r.e+r.d = 0 → 9 ≤ r.B → 3 ≤ r.y → r.A ≤ 3) &&
  (decide (r.a ≤ 7 → 7 ≤ r.A → r.x = 2 → r.m = 2 ∧ r.y = 2) &&
  (decide (r.a ≤ 7 → 7 ≤ r.A → r.x = 4 → r.b ≤ 6 → r.y ≤ 4 →
      r.m ≤ 8 ∧ (r.e+r.d = 0 → min r.B 6 ≤ r.y+2)) &&
  decide (r.e = 1 → r.d = 0 → 9 ≤ r.B → r.m ≤ 14 ∧ (r.a ≤ 6 → r.x ≤ 4 →
      4 ≤ r.y → r.h < r.A → r.h < 6 → r.m ≤ 6))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem riskCases : accepted.all testRisk = true := by decide +kernel

structure Safe (u : Block) : Prop where
  zero : u.e+u.d = 0 → 9 ≤ u.b → 3 ≤ u.y → u.a ≤ 3
  left2 : u.a = 7 → u.x = 2 → u.m = 2 ∧ u.y = 2
  left4 : u.a = 7 → u.x = 4 → u.b ≤ 6 → u.y ≤ 4 →
    u.m ≤ 8 ∧ (u.e+u.d = 0 → u.b ≤ u.y+2)
  right : u.e = 1 → u.d = 0 → 9 ≤ u.b → u.m ≤ 14 ∧
    (u.a ≤ 6 → u.x ≤ 4 → 4 ≤ u.y → u.h < u.a → u.m ≤ 6)

lemma safe_of_list (h : Listed accepted u) : Safe u := by
  obtain ⟨r,mem,f⟩ := h
  have ch := List.all_eq_true.mp riskCases r mem
  simp only [testRisk,Bool.and_eq_true,decide_eq_true_eq] at ch
  obtain ⟨z,l,k,w⟩ := ch
  have la := f.la
  have ua := f.ua
  have lb := f.lb
  have ub := f.ub
  simp only [clip,limit] at la ua lb ub
  rw [← f.e,← f.d,← f.y] at z
  rw [← f.x,← f.m,← f.y] at l
  rw [← f.x,← f.y,← f.m,← f.e,← f.d] at k
  rw [← f.e,← f.d,← f.m,← f.x,← f.y,← f.h] at w
  constructor
  · intro e b y
    have := z e (by omega) y
    omega
  · intro a x
    exact l (by omega) (by omega) x
  · intro a x b y
    obtain ⟨m,p⟩ := k (by omega) (by omega) x (by omega) y
    refine ⟨m,fun hd => ?_⟩
    have := p hd
    omega
  · intro e d b
    obtain ⟨m,p⟩ := w e d (by omega)
    exact ⟨m, fun a x y g => p (by omega) x y (by omega) (by omega)⟩

lemma both (hu : Built u) (m : 1 < u.m) : 2 ≤ u.x ∧ 2 ≤ u.y := by
  cases hu with
  | atom _ _ => exact (lt_irrefl 1 m).elim
  | node hl hr _ _ e _ =>
    have xl := hl.basic.2.1
    have yr := hr.basic.2.2.1
    rw [e.degL,e.degR]
    omega

lemma drop_right (l : Link u v w t) (vm : 1 < v.m) (lo : u.b ≤ w.a) :
    v.h < v.a := by
  rw [← l.join]
  by_contra! h
  have a := Nat.add_le_add (Nat.mul_le_mul_left u.m h) (Nat.mul_le_mul_left v.i lo)
  rw [← Nat.add_mul] at a
  exact (l.rstrict vm).not_ge a

/-- Zero slack at the parent forces the entire left deficit to be spent
on extra edges. A tall right end forces the right child to spend excess. -/
lemma budget (C : Catalog) (hu : Built u) (hv : Built v) (l : Link u v w t)
    (e : w.e = 2) (d : w.d = 0) (b : 9 ≤ w.b) (x : 3 ≤ w.x) (y : 6 ≤ w.y) :
    t = u.d ∧ v.d = 0 ∧ u.e+u.d+v.e = 2 ∧ u.b = u.y+v.x ∧
    1 < v.m ∧ 2 ≤ u.y ∧ 2 ≤ v.x ∧ 1 ≤ v.e ∧ Safe u := by
  have cost := l.cost
  have pvt := l.pvt
  have miss := l.missing
  have ext := l.extra
  have lx := l.degL
  have ry := l.degR
  have um := hu.degreeBound.1
  have vm := hv.degreeBound.2
  have ug := (both hu (by omega)).2
  have vg := (both hv (by omega)).1
  have pos : 1 ≤ v.e := by
    by_contra! z
    have small := (safe_of_list (C hv (by omega))).zero (by omega)
      (by rw [← l.right];exact b) (by omega)
    rw [← l.join] at small
    omega
  exact ⟨by omega,by omega,by omega,by omega,by omega,ug,vg,pos,
    safe_of_list (C hu (by omega))⟩

end SkylineHigh.Cert.Risk

namespace SkylineHigh.Cert.Risk
variable {u v w : Block} {t : ℕ}

lemma short_step (hv : Built v) (a : v.a ≤ 6) (x : v.x = 2)
    (m : 7 ≤ v.m) (low : v.h < v.a) : False := by
  have e := hv.edgeSlope (by omega)
  rw [hv.firstOne x, Nat.mul_one, Nat.one_mul] at e
  have le := Nat.mul_le_mul_left (v.m-1) (show v.h + 1 ≤ v.a by omega)
  rw [Nat.mul_add,Nat.mul_one] at le
  omega

lemma small_front (C : Catalog) (hw : Built w)
    (e : w.e = 2) (d : w.d = 0) (a : w.a = 7) (b : 9 ≤ w.b)
    (x : w.x = 5) (y : 6 ≤ w.y) (h : w.h ≤ 6) (m : 15 ≤ w.m) : False := by
  cases hw with
  | atom _ _ => change 0 = 2 at e; omega
  | @node u v _ _ w t _ hu hv _ _ l _ =>
    obtain ⟨t0,vd,tot,mid,vm,uy,vx,pos,S⟩ :=
      budget C hu hv l e d b (by omega) y
    rw [l.firstH] at h
    rw [l.left] at a
    rw [l.right] at b
    rw [l.degL] at x
    rw [l.degR] at y
    rw [l.span] at m
    have va : v.a ≤ 6 := by rwa [← l.join]
    have drop := drop_right l vm (by rw [l.left];omega)
    obtain ⟨len,extra⟩ := S.left4 a (by omega) h (by omega)
    by_cases empty : u.e+u.d = 0
    · have bound := extra empty
      exact short_step hv va (by omega) (by omega) drop
    · have sv := safe_of_list (C hv (by omega))
      have r := (sv.right (by omega) vd b).2 va (by omega) (by omega) drop
      omega

lemma first_height (hw : Built w) (l : Link u v w t)
    (a : w.a = 7) (m : 17 ≤ w.m) (sl : 8*(w.b-7) < w.m) (um : u.m = 2) :
    u.b = 7 := by
  have edge := hw.edgeSlope (by omega)
  rw [l.first,l.firstH,um,a] at edge
  have ch := l.chord
  rw [a,um] at ch
  have span := l.span
  apply le_antisymm
  · by_contra! h
    have low := Nat.mul_le_mul_left w.m (show 8 ≤ u.b by omega)
    omega
  · by_contra! h
    have hi := Nat.mul_le_mul_left (w.m-1) (show u.b ≤ 6 by omega)
    omega

end SkylineHigh.Cert.Risk

namespace SkylineHigh.Cert
open Risk

/-- There is no excess-two block capable of the remaining transition
from height seven to a peak of at least nine. -/
theorem dangerous : Catalog → Dangerous := by
  intro C w hw e d a b x y sl
  have m : 17 ≤ w.m := by omega
  have whole := hw
  cases hw with
  | atom _ _ => change 0 = 2 at e; omega
  | @node u v _ _ w t _ hu hv _ _ l _ =>
    obtain ⟨t0,vd,tot,mid,vm,_,_,pos,S⟩ :=
      budget C hu hv l e d b (by omega) (by omega)
    have ua := l.left.symm.trans a
    have vb : 9 ≤ v.b := by rwa [← l.right]
    rw [l.degL] at x
    rw [l.degR] at y
    obtain ⟨um,uy⟩ := S.left2 ua (by omega)
    have ub := first_height whole l a m sl um
    have cap := drop_right l vm (by omega)
    have va := l.join.symm.trans ub
    have span := l.span
    by_cases ev : v.e = 1
    · have M := ((safe_of_list (C hv (by omega))).right ev vd vb).1
      omega
    · exact small_front C hv (by omega) vd va vb (by omega) (by omega)
        (by omega) (by omega)

end SkylineHigh.Cert

namespace SkylineHigh.Cert

def Low : Prop :=
  ∀ {A y u v : ℕ} {d : ℤ}, Arm A y u v d → A ≤ 7 →
    d ≤ 4 ∧ (3 ≤ d → 6 ≤ A ∧ 2*u ≤ v) ∧ (4 ≤ d → A = 7 ∧ y = 4 ∧ 8*u ≤ v)

end SkylineHigh.Cert

namespace SkylineHigh.Cert

def caps : List (List (List ℕ)) := [
  [[0, 0, 0, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 0], [0, 8, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 0], [0, 16, 0, 0, 0, 0], [0, 4, 0, 0, 0, 0], [0, 3, 0, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 0], [0, 24, 0, 0, 0, 0], [0, 8, 4, 0, 0, 0], [0, 6, 3, 0, 0, 0], [0, 2, 0, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 0], [0, 32, 0, 0, 0, 0], [0, 12, 8, 0, 0, 0], [0, 8, 6, 0, 0, 0], [0, 4, 2, 0, 0, 0], [0, 2, 0, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 0], [0, 40, 0, 0, 0, 0], [0, 16, 12, 4, 0, 0], [0, 11, 8, 2, 0, 0], [0, 8, 3, 2, 0, 0], [0, 4, 2, 0, 0, 0], [0, 3, 0, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 0], [0, 48, 0, 0, 0, 0], [0, 20, 4, 0, 0, 0], [0, 14, 11, 4, 0, 0], [0, 10, 4, 3, 1, 0], [0, 5, 3, 2, 0, 0], [0, 4, 2, 1, 0, 0], [0, 4, 2, 0, 0, 0]]]

/-- The entry at (A,y,k) bounds eight times the incoming slope of
an increasing arm reaching A, supplying y neighbors and gaining at least k. -/
def cap (A y k : ℕ) : ℕ := ((caps.getD A []).getD y []).getD k 0

def scan (n : ℕ) (test : ℕ → Bool) : Bool := (List.range (n+1)).all test

theorem scan_at {n k : ℕ} {p : ℕ → Bool} (h : scan n p = true)
    (le : k ≤ n) : p k = true := List.all_eq_true.mp h k
  (List.mem_range.mpr (by omega))

def lowPass (r : Row) (a b : ℕ) : Bool :=
  if r.d = 0 ∧ r.a ≤ a ∧ a ≤ r.A ∧ r.b ≤ b ∧ b ≤ r.B ∧ a < b then
    scan 5 fun g => decide (0 < g →
      (1 < g+r.e → 8*(b-a) < cap a (a-r.x) (g+r.e-1)*r.m) →
      8*(b-a) ≤ cap b r.y g * r.m)
  else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem lowPassCert : accepted.all (fun r => scan 7 (fun a => scan 7 (lowPass r a))) =
    true := by decide +kernel

theorem finishCert :
    scan 7 (fun a => scan 7 (fun y => decide (
      cap a y 5 = 0 ∧
      (0 < cap a y 2 → 4 ≤ a) ∧
      (0 < cap a y 3 → 6 ≤ a ∧ cap a y 3 ≤ 4) ∧
      (0 < cap a y 4 → a = 7 ∧ y = 4 ∧ cap a y 4 ≤ 1) ∧
      (2 ≤ y → y ≤ a → 5 ≤ a → 8*(a-4) ≤ cap a y 1 * y) ∧
      (2 ≤ y → y ≤ a → a = 7 → 8 ≤ cap a y 2 * y)))) = true := by decide +kernel

def Pressure (A y u v : ℕ) (d : ℤ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 5 → (k:ℤ) ≤ d → 8*u ≤ cap A y k * v

theorem pressure_facts {A y u v : ℕ} {d : ℤ} (h : Pressure A y u v d)
    (a : A ≤ 7) (b : y ≤ A) (p : 0 < u) :
    d ≤ 4 ∧ (2 ≤ d → 4 ≤ A) ∧ (3 ≤ d → 6 ≤ A ∧ 2*u ≤ v) ∧
      (4 ≤ d → A = 7 ∧ y = 4 ∧ 8*u ≤ v) := by
  have info := of_decide_eq_true (scan_at (scan_at finishCert a) (b.trans a))
  rcases info with ⟨k5,k2,k3,k4,_⟩
  have cert (k : ℕ) (hk : 1 ≤ k) (kb : k ≤ 5) (hd : (k:ℤ) ≤ d) :
      0 < cap A y k ∧ 8*u ≤ cap A y k*v := by
    have w := h k hk kb hd
    refine ⟨?_,w⟩
    by_contra! g
    rw [Nat.eq_zero_of_le_zero g,zero_mul] at w
    omega
  refine ⟨?_,fun hd => k2 (cert 2 (by decide) (by decide) (by omega)).1,?_,?_⟩
  · by_contra! z
    have x := (cert 5 (by decide) (by decide) (by omega)).1
    omega
  · intro hd
    have w := cert 3 (by decide) (by decide) (by omega)
    exact ⟨(k3 w.1).1,by have := w.2.trans (Nat.mul_le_mul_right v (k3 w.1).2);omega⟩
  · intro hd
    have w := cert 4 (by decide) (by decide) (by omega)
    exact ⟨(k4 w.1).1,(k4 w.1).2.1,by
      have := w.2.trans (Nat.mul_le_mul_right v (k4 w.1).2.2);omega⟩

theorem pressure_move {A z u v B m x y e : ℕ} {d : ℤ}
    (table : Catalog) (h : Pressure A z u v d) (st : Step A B m x y e)
    (deg : z + x = A) (inc : A < B) (bound : B ≤ 7)
    (slope : (B-A)*v < u*m) (small : e ≤ 1) :
    Pressure B y (B-A) m (d+1-e) := by
  obtain ⟨i,h₀,j,k,built⟩ := st
  obtain ⟨r,rmem,f⟩ := table built small
  rcases f with ⟨hm,hx,hy,he,hd,_,_,_,_,la,ua,lb,ub⟩
  change m = r.m at hm
  change x = r.x at hx
  change y = r.y at hy
  change e = r.e at he
  change 0 = r.d at hd
  have ca : clip A = A := min_eq_left (by unfold limit;omega)
  have cb : clip B = B := min_eq_left (by unfold limit;omega)
  change r.a ≤ clip A at la
  change clip A ≤ r.A at ua
  change r.b ≤ clip B at lb
  change clip B ≤ r.B at ub
  rw [ca] at la ua
  rw [cb] at lb ub
  have b := scan_at (scan_at (List.all_eq_true.mp lowPassCert r rmem)
    (show A ≤ 7 by omega)) bound
  rw [lowPass,if_pos ⟨hd.symm,la,ua,lb,ub,inc⟩] at b
  intro g gp gb gd
  have q := of_decide_eq_true (scan_at b gb)
  rw [← hx,← hy,← he,← hm,show A-x=z by omega] at q
  apply q gp
  intro gg
  have hp := h (g+e-1) (by omega) (by omega) (by omega)
  refine Nat.lt_of_mul_lt_mul_right (a := v) ?_
  have t := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left slope (show 0<8 by decide))
    (show 8*(u*m) ≤ cap A z (g+e-1)*v*m by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right m hp)
  show 8*(B-A)*v < cap A z (g+e-1)*m*v
  rwa [Nat.mul_assoc 8, Nat.mul_right_comm (cap _ _ _) m v]

theorem pressure_spend {A z u v B m x y e : ℕ} {d : ℤ}
    (h : Pressure A z u v d) (st : Step A B m x y e)
    (deg : z + x = A) (inc : A < B) (bound : B ≤ 7)
    (up : 0 < u) (large : 2 ≤ e) :
    Pressure B y (B-A) m (d+1-e) := by
  obtain ⟨i,h₀,j,k,hs⟩ := st
  have b : y ≤ B := hs.basic.2.2.2.2
  have f : y ≤ m := hs.degreeBound.2
  have big (r : Block) (hr : Built r) (g : 2 ≤ r.e) : 2 ≤ r.y := by
    cases hr with
    | atom => change 2 ≤ 0 at g; omega
    | @node a b _ _ w t _ _ h₂ _ _ l _ =>
      have hb := h₂.basic.2.2.1
      have hh := l.degR
      omega
  have y2 : 2 ≤ y := big _ hs large
  obtain ⟨h4,h2,h3,hx⟩ := pressure_facts h (by omega) (by omega) up
  have data := of_decide_eq_true (scan_at (scan_at finishCert bound) (b.trans bound))
  intro g gp _ hd
  by_cases g1 : g = 1
  · subst g
    have hA := h2 (by omega)
    have ko := data.2.2.2.2.1 y2 b (by omega)
    refine le_trans ?_ (ko.trans (Nat.mul_le_mul_left _ f))
    omega
  have hA := (h3 (by omega)).1
  have g2 : g = 2 := by
    by_contra ng
    have := (hx (by omega)).1
    omega
  subst g
  have ko := data.2.2.2.2.2 y2 b (by omega)
  refine le_trans ?_ (ko.trans (Nat.mul_le_mul_left _ f))
  omega

theorem low (table : Catalog) : Low := by
  have all {A z u v : ℕ} {d : ℤ} (h : Arm A z u v d) (hb : A ≤ 7) :
      z ≤ A ∧ 0 < u ∧ Pressure A z u v d := by
    induction h with
    | point =>
      refine ⟨Nat.zero_le _,by decide,?_⟩
      intro k kp _ kd
      omega
    | @join A z u v B m x y e d prev st deg inc mp slope ih =>
      obtain ⟨_,up,hh⟩ := ih (by omega)
      have yy : y ≤ B := by
        obtain ⟨_,_,_,_,b⟩ := st
        exact b.basic.2.2.2.2
      refine ⟨yy,by omega,?_⟩
      by_cases ec : e ≤ 1
      · exact pressure_move table hh st deg inc hb slope ec
      exact pressure_spend hh st deg inc hb up (by omega)
  intro A y u v d h hb
  obtain ⟨zy,up,hh⟩ := all h hb
  have facts := pressure_facts hh hb zy up
  exact ⟨facts.1,facts.2.2⟩

end SkylineHigh.Cert

namespace SkylineHigh.Cert.Crest
variable {A B x y z u v m e : ℕ} {d : ℤ}

/-- Possible steps with a high right endpoint, of excess zero or one. -/
def test (r : Row) : Bool :=
  decide (8 ≤ r.B → r.d = 0 → r.e = 0 → r.y ≤ 5 ∧
    (6 ≤ r.A → r.m ≤ 2 ∧ r.x ≤ 2)) &&
  (decide (8 ≤ r.B → r.d = 0 → r.e = 1 → r.a ≤ 7 → 7 ≤ r.A → r.x = 3 → r.m ≤ 8) &&
  decide (9 ≤ r.B → r.d = 0 → r.e = 1 → 6 ≤ r.A → r.y ≤ 6))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verified : accepted.all test = true := by decide +kernel

lemma short (c : Catalog) (s : Step A B m x y e) (b : 8 ≤ B) (small : e ≤ 1) :
    (e = 0 → y ≤ 5 ∧ (6 ≤ A → m ≤ 2 ∧ x ≤ 2)) ∧
    (e = 1 → A = 7 → x = 3 → m ≤ 8) ∧
    (e = 1 → 6 ≤ A → 9 ≤ B → y ≤ 6) := by
  obtain ⟨i,h,j,k,w⟩ := s
  obtain ⟨r,mem,f⟩ := c w (show e+0 ≤ 1 from small)
  have testok := List.all_eq_true.mp verified r mem
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at testok
  obtain ⟨p,q,t⟩ := testok
  have lo : r.a ≤ clip A := f.la
  have hi : clip A ≤ r.A := f.ua
  have hi' : clip B ≤ r.B := f.ub
  simp only [clip,limit] at lo hi hi'
  rw [← f.d,← f.e,← f.x,← f.m,← f.y] at p
  rw [← f.d,← f.e,← f.x,← f.m] at q
  rw [← f.d,← f.e,← f.y] at t
  refine ⟨fun ez => ?_,fun eo a hx => ?_,fun eo a b' => ?_⟩
  · obtain ⟨cap,sh⟩ := p (by omega) rfl ez
    exact ⟨cap,fun a => sh (by omega)⟩
  · exact q (by omega) rfl eo (by omega) (by omega) hx
  · exact t (by omega) rfl eo (by omega)

lemma dropping {k : ℕ} (run : k*u ≤ v) (slope : (B-A)*v < u*m) :
    k*(B-A) < m := by
  by_contra! h
  have bad := Nat.mul_le_mul_left u h
  rw [show u*(k*(B-A)) = (B-A)*(k*u) by ring] at bad
  exact slope.not_ge (bad.trans (Nat.mul_le_mul_left (B-A) run))

def HighArm (A y u v : ℕ) (d : ℤ) : Prop :=
  d ≤ 3 ∧ (3 ≤ d → A ≤ y + 2 → A = 8 ∧ 2*u ≤ v)

lemma extension (C : Catalog) (D : Dangerous)
    (a : A < B) (b : 8 ≤ B) (s : Step A B m x y e) (pay : z+x = A)
    (sl : (B-A)*v < u*m)
    (lim : d ≤ 4)
    (fast : 3 ≤ d → 6 ≤ A ∧ ((A ≤ 7 ∨ A ≤ z+2) → 2*u ≤ v))
    (slow : 4 ≤ d → A = 7 ∧ z = 4 ∧ 8*u ≤ v) :
    HighArm B y (B-A) m (d+1-e) := by
  by_cases ez : e = 0
  · obtain ⟨cap,hi⟩ := (short C s b (by omega)).1 ez
    have bound : d ≤ 2 := by
      by_contra! h
      obtain ⟨a6,g⟩ := fast (by omega)
      obtain ⟨m2,x2⟩ := hi a6
      have := dropping (g (by omega)) sl
      omega
    unfold HighArm
    omega
  by_cases eo : e = 1
  · obtain ⟨q,t⟩ := (short C s b (by omega)).2
    have bound : d ≤ 3 := by
      by_contra! h
      obtain ⟨a7,z4,g⟩ := slow (by omega)
      have := q eo a7 (by omega)
      have := dropping g sl
      omega
    refine ⟨by omega,fun big close => ?_⟩
    obtain ⟨a6,g⟩ := fast (by omega)
    have eq : B = 8 := by
      by_contra! high
      have := t eo a6 (by omega)
      omega
    have := dropping (g (by omega)) sl
    omega
  refine ⟨by omega,fun big close => ?_⟩
  obtain ⟨a7,z4,g⟩ := slow (by omega)
  have wide := dropping g sl
  have eq : B = 8 := by
    by_contra! high
    obtain ⟨i,h,j,k,w⟩ := s
    exact D w (show e = 2 by omega) rfl a7 (show 9 ≤ B by omega)
      (show x = 3 by omega) (show 7 ≤ y by omega) (by simpa only [a7] using wide)
  omega

lemma arm (C : Catalog) (D : Dangerous) (L : Low)
    (h : Arm A y u v d) (hi : 8 ≤ A) : HighArm A y u v d := by
  induction h with
  | point _ => unfold HighArm;omega
  | @join A z u v B m x y e d arm step pay lt _ sl ih =>
    apply extension C D lt hi step pay sl
    · by_cases lo : A ≤ 7
      · exact (L arm lo).1
      · exact (ih (by omega)).1.trans (by decide)
    · intro huge
      by_cases lo : A ≤ 7
      · obtain ⟨a6,b⟩ := (L arm lo).2.1 huge
        exact ⟨a6,fun _ => b⟩
      have z0 := (ih (by omega)).2 huge
      exact ⟨by omega,fun p => (z0 (by omega)).2⟩
    · intro huge
      by_cases lo : A ≤ 7
      · exact (L arm lo).2.2 huge
      have := (ih (by omega)).1
      omega

end SkylineHigh.Cert.Crest

namespace SkylineHigh.Cert

theorem high : SplitGoal → HullGoal → Catalog → Dangerous → Low →
    OMA.R_oeis_a401614_R1_H2_R2_H1_R1.H1 := by
  intro split hull C D L n s hs tall
  obtain ⟨H,x,y,u,v,w,z,d,g,hi,left,right,eq⟩ := hull split hs tall
  obtain ⟨a,b⟩ := Crest.arm C D L left (by omega)
  have c := (Crest.arm C D L right (by omega)).1
  have cast : (∑ i, (s i : ℤ)) = ((∑ i, s i : ℕ) : ℤ) := by rw [Nat.cast_sum]
  rcases eq with ⟨_,cost⟩|⟨m,i,j,e,st,ln,_,cost⟩
  · omega
  by_cases h : e = 0
  · have short := ((Crest.short C st (by omega) (by omega)).1 h).2 (by omega)
    have small : d ≤ 2 := by
      by_contra! big
      have := (b (by omega) (by omega)).1
      omega
    omega
  · omega

end SkylineHigh.Cert

open SkylineHigh SkylineHigh.Cert

theorem OMA.solution : OMA.R_oeis_a401614_R1_H2_R2_H1_R1.H1 :=
  high splitGoal hull catalog (dangerous catalog) (low catalog)
