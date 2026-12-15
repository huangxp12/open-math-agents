import OMAStatements.S_oeis_a342957

-- Credit: @huangxp12
-- Shorter proof of the conditional result in OEIS A342957.
-- The statement and first proof are due to @sobrien032 (PR 60897).
-- Use the given product as the witness for the infimum. Comparing
-- four times that product avoids division and a case split on n.

open OMA.S_oeis_a342957 ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_oeis_a342957.main := by
  constructor
  · intro n p q hp hq h
    have e : A342956 (p * q) = n := by
      rw [A342956, (Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).sum_eq,
        List.sum_append, Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq,
        List.sum_singleton, List.sum_singleton, ← h, cardFactors_pow,
        cardFactors_apply_prime Nat.prime_two, mul_one]
    refine ⟨e, Nat.sInf_le (s := {k : ℕ | 0 < k ∧ A342956 k = n})
      ⟨mul_pos hp.pos hq.pos, e⟩, ?_⟩
    have h₁ := four_mul_le_sq_add p q
    rw [← h, ← pow_mul] at h₁
    have h₂ : (2 : ℕ) ^ (n * 2) ≤ 2 ^ (2 * n - 2 + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at h₂
    nlinarith
  · intro g n hn
    exact g _ (lt_of_lt_of_le (by decide : 2 < (2 : ℕ)^2)
      (Nat.pow_le_pow_right (by decide) hn)) (even_two.pow_of_ne_zero (by omega))

