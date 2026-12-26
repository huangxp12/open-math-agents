import OMAReductions.R_oeis_a269361_R1_H1_R1_H2_R1

-- Step oeis-a269361.R1.H1.R1.H2.R1.H1 of @walterreade's split.
-- Credit: @huangxp12
-- Source: https://oeis.org/A269361
-- Following the small-neighbor criterion of @jiyongparkphysics in R1.H1.R1,
-- we exhibit a neighbor m of 3*p with m < p throughout this new block.
-- This works for composite p as well. We only need 1 <= m <= 2733
-- with m = 1 mod 4. The kernel checks the search bound directly.
-- The bit lemma is from @JinhyeokYun's merged R1 reduction.

namespace A269361Triples
open OMA.S_oeis_a269361

private def works (p j : ℕ) : Bool :=
  let x := (3*p)*(4*j+1)
  decide (x &&& (2*x) = 0)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem covers : (List.range 250).all (fun i =>
    (List.range 684).any (works (8195+4*i))) = true := by
  decide +kernel

private theorem small (p : ℕ) (lo : 8191 < p) (hi : p ≤ 9191) (hr : p%4 = 3) :
    ∃ m : ℕ, Odd m ∧ m < p ∧ IsFibbinary ((3*p)*m) := by
  let i := (p-8195)/4
  have hi' : i < 250 := by dsimp [i]; omega
  have eq : 8195 + 4*i = p := by dsimp [i]; omega
  have found := List.all_eq_true.mp covers i (List.mem_range.mpr hi')
  change (List.range 684).any (works (8195 + 4*i)) = true at found
  rw [eq] at found
  obtain ⟨j,hj,h⟩ := List.any_eq_true.mp found
  have bound := List.mem_range.mp hj
  exact ⟨4*j+1, ⟨2*j, by omega⟩, by omega, FibGraph.fibOfMask (of_decide_eq_true h)⟩

end A269361Triples

theorem OMA.solution : OMA.R_oeis_a269361_R1_H1_R1_H2_R1.H1 := by
  intro p lo hi _ hr exception
  obtain ⟨m,odd,small,good⟩ := A269361Triples.small p lo hi hr
  apply False.elim
  apply exception
  exact ⟨m, odd, fun q _ hd => (Nat.le_of_dvd odd.pos hd).trans_lt small, good⟩
