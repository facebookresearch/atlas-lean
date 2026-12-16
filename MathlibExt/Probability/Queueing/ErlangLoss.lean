/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import MathlibExt.Probability.MarkovChain.BirthDeathBalance

/-!
# Erlang's loss formula

For `c` circuits (`c = 0` included), arrival rate `λ ≥ 0` and per-circuit service rate `μ > 0`, the
normalized solution of the adjacent birth–death balance equations has weights
`(λ / μ)^n / n!` on states `0` through `c`. No condition `λ / μ < 1` is needed.
The mass at `c` is the Erlang loss formula; stationarity and loss as seen by an
arriving call are separate claims.

## References

- José Figueroa-O’Farrill, [*Mathematics for Informatics 4a*, Lecture 21][lecture],
  University of Edinburgh, 4 April 2012, slides 4–6 (telecom circuits).
- `ProbabilityTheory.birthDeathBalanceWeights_normalized` supplies the normalization of
  the general birth–death product weights.

[lecture]: https://webhomes.maths.ed.ac.uk/~jmf/Teaching/mi4a/Lecture21-2012.04.04.pdf
-/

open scoped BigOperators

namespace ProbabilityTheory

/-- **Erlang's loss formula.** Let `c : ℕ` (`c = 0`, a single state, included), `λ ≥ 0`, `μ > 0`,
and `ρ = λ / μ`.
The birth rate is `λ` below capacity and zero at `c` (a blocked arrival does not change the
state), and the death rate at positive state `n` is `n * μ`. A real vector `π` on
`{0, …, c}` is nonnegative, sums to one and satisfies `λ * π n = (n + 1) * μ * π (n + 1)`
for `0 ≤ n < c` exactly when each `π n` is the weight `ρ^n / n!` divided by the sum of those
weights over `0, …, c`. In particular this specifies the unique solution and its full-state
mass (at `Fin.last c`). The term at zero is `ρ^0 / 0! = 1` even when `λ = 0`, so the
normalizing sum is positive; no upper bound on `ρ` is assumed. This is a balance-law result,
not a stationarity or an arrival-seen probability result.

Source: José Figueroa-O’Farrill, *Mathematics for Informatics 4a*, Lecture 21, slides 4–6. -/
public theorem erlang_loss_balance_iff (c : ℕ) {arrival service : ℝ}
    (harrival : 0 ≤ arrival) (hservice : 0 < service) (π : Fin (c + 1) → ℝ) :
    let ρ := arrival / service
    let w : Fin (c + 1) → ℝ := fun j ↦ ρ ^ j.val / j.val.factorial
    ((∀ j, 0 ≤ π j) ∧ (∑ j, π j) = 1 ∧
        ∀ i : Fin c, arrival * π i.castSucc = (i.succ.val : ℝ) * service * π i.succ) ↔
      ∀ j, π j = w j / (∑ i, w i) := by
  intro ρ w
  let birth (n : ℕ) : ℝ := if n < c then arrival else 0
  let death (n : ℕ) : ℝ := (n : ℝ) * service
  let θ (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, birth i / death (i + 1)
  have hbirth (n : ℕ) : 0 ≤ birth n := by
    dsimp only [birth]
    split
    · exact harrival
    · exact le_rfl
  have hdeath (n : ℕ) : 0 < death (n + 1) :=
    mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hservice
  have hnormalize := birthDeathBalanceWeights_normalized birth death hbirth hdeath
  have htrunc : (∀ n, c < n → θ n = 0) ∧ Summable θ :=
    hnormalize.2 c (ite_eq_right (lt_irrefl c))
  obtain ⟨hθ_tail, hθ_summable⟩ := htrunc
  have hθ_on (j : Fin (c + 1)) : θ j = w j := by
    calc
      θ j = ∏ i ∈ Finset.range j.val, ρ / (↑(i + 1 : ℕ) : ℝ) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hic : i < c := (Finset.mem_range.mp hi).trans_le (Nat.le_of_lt_succ j.isLt)
        dsimp only [death, ρ]
        rw [show birth i = arrival from ite_eq_left hic, div_div, mul_comm service]
      _ = w j := by
        dsimp only [w]
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
          Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  -- Extend the finite vector by zero to use the balance theorem on `ℕ`.
  let p (n : ℕ) : ℝ := if hn : n < c + 1 then π ⟨n, hn⟩ else 0
  have hp (j : Fin (c + 1)) : p j = π j := dite_eq_left j.isLt
  have hp_tail (n : ℕ) (hn : c < n) : p n = 0 := dite_eq_right (by omega)
  have hasSum_truncated (f : ℕ → ℝ) (hf : ∀ n, c < n → f n = 0) :
      HasSum f (∑ j : Fin (c + 1), f j) := by
    rw [Fin.sum_univ_eq_sum_range]
    exact hasSum_sum_of_ne_finset_zero (s := Finset.range (c + 1)) fun n hn ↦
      hf n (by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hn)
  have hp_sum : HasSum p (∑ j, π j) := by
    simpa only [hp] using hasSum_truncated p hp_tail
  have hθ_sum : ∑' n, θ n = ∑ j, w j := by
    simpa only [hθ_on] using (hasSum_truncated θ hθ_tail).tsum_eq
  have hedge (i : Fin c) :
      (birth i * p i = death (i.val + 1) * p (i.val + 1)) ↔
        arrival * π i.castSucc = (i.succ.val : ℝ) * service * π i.succ := by
    rw [show birth i = arrival from ite_eq_left i.isLt]
    change (arrival * p i.castSucc = (i.succ.val : ℝ) * service * p i.succ) ↔ _
    rw [hp i.castSucc, hp i.succ]
  calc
    _ ↔ (∀ n, 0 ≤ p n) ∧ HasSum p 1 ∧
        (∀ n, birth n * p n = death (n + 1) * p (n + 1)) := by
      constructor
      · rintro ⟨hnonneg, hsum, hbal⟩
        refine ⟨fun n ↦ ?_, hsum ▸ hp_sum, fun n ↦ ?_⟩
        · by_cases hn : n < c + 1
          · simpa only [p, dite_eq_left hn] using hnonneg ⟨n, hn⟩
          · rw [hp_tail n (by omega)]
        · by_cases hn : n < c
          · exact (hedge ⟨n, hn⟩).2 (hbal ⟨n, hn⟩)
          · rw [show birth n = 0 from ite_eq_right hn, hp_tail (n + 1) (by omega),
              zero_mul, mul_zero]
      · rintro ⟨hnonneg, hsum, hbal⟩
        exact ⟨fun j ↦ hp j ▸ hnonneg j, hp_sum.unique hsum, fun i ↦ (hedge i).1 (hbal i)⟩
    _ ↔ Summable θ ∧ (∀ n, p n = θ n / (∑' i, θ i)) := hnormalize.1 p
    _ ↔ _ := by
      constructor
      · rintro ⟨_, hformula⟩ j
        simpa only [hp j, hθ_on j, hθ_sum] using hformula j.val
      · intro hformula
        refine ⟨hθ_summable, fun n ↦ ?_⟩
        by_cases hn : n < c + 1
        · let j : Fin (c + 1) := ⟨n, hn⟩
          change p j = θ j / (∑' i, θ i)
          rw [hp j, hθ_on j, hθ_sum, hformula j]
        · have hcn : c < n := by omega
          rw [hp_tail n hcn, hθ_tail n hcn, zero_div]

end ProbabilityTheory
