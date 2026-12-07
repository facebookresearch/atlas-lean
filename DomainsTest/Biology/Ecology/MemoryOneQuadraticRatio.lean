/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.MemoryOneQuadraticRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for memory-one payoffs as ratios of quadratic forms

* Against unconditional cooperation `(1, 1, 1, 1)`, the strategies `(0, 0, 0, 0)`,
  `(1/2, 0, 0, 0)` and `(1/2, 0, 0, 1/2)` all earn `T`, so all three are best responses when `T`
  is the largest stage payoff (Glynatsi and Knight's example of several best responses).
* Unconditional defection `(0, 0, 0, 0)` earns `a / ā` against every `q`, the ratio of the two
  constant terms, when `ā ≠ 0`.
* Two uniformly random players earn the mean stage payoff `(R + S + T + P) / 4`.
* The strategy `(1, 1, 0, 0)`, which repeats its own last move, makes the denominator vanish
  against every `q`: its outcome chain never has a unique stationary distribution.

## References

* N. E. Glynatsi and V. A. Knight, "Using a theory of mind to find best responses to
  memory-one strategies", Scientific Reports 10 (2020), 17287, Theorem 1 and the remarks
  before Theorem 2.
-/

open Matrix WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted
open Domains.Biology.Ecology.MemoryOneQuadraticRatio

namespace DomainsTest.Biology.Ecology.MemoryOneQuadraticRatio

private theorem isStrategy_of_mem {p : Fin 4 → ℝ} (h : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    IsStrategy p := fun i => ⟨(h i).1, (h i).2⟩

private theorem isStrategy_allC : IsStrategy ![1, 1, 1, 1] :=
  isStrategy_of_mem fun i => by fin_cases i <;> norm_num

/- Against unconditional cooperation, `(p₁, 0, 0, p₄)` with `p₁ < 1` has denominator
`1 - p₁` and earns `T`. -/
private theorem longRunPayoff_allC {R S T P a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (ha1 : a < 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    payoffDenominator ![1, 1, 1, 1] ![a, 0, 0, b] = 1 - a ∧
      longRunPayoff R S T P ![a, 0, 0, b] ![1, 1, 1, 1] = T := by
  have hden : payoffDenominator ![1, 1, 1, 1] ![a, 0, 0, b] = 1 - a := by
    simp [payoffDenominator, quadraticForm, denominatorQ, denominatorC, denominatorA,
      dotProduct, mulVec, Fin.sum_univ_four]
    ring
  have hnum : payoffNumerator R S T P ![1, 1, 1, 1] ![a, 0, 0, b] = T * (1 - a) := by
    simp [payoffNumerator, quadraticForm, numeratorQ, numeratorC, numeratorA, dotProduct,
      mulVec, Fin.sum_univ_four]
    ring
  have hp : IsStrategy ![a, 0, 0, b] :=
    isStrategy_of_mem fun i => by fin_cases i <;> simp [ha.1, ha.2, hb.1, hb.2]
  have hne : (1 : ℝ) - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt ha1)
  refine ⟨hden, ?_⟩
  rw [longRunPayoff_eq_div hp isStrategy_allC (by rw [hden]; exact hne), hden, hnum,
    mul_div_assoc, div_self hne, mul_one]

/- No long-run payoff against unconditional cooperation exceeds `T` when `T` is the largest
stage payoff. -/
private theorem longRunPayoff_allC_le {R S T P : ℝ} (hR : R ≤ T) (hS : S ≤ T) (hP : P ≤ T)
    {p : Fin 4 → ℝ} (hp : IsStrategy p) : longRunPayoff R S T P p ![1, 1, 1, 1] ≤ T := by
  obtain ⟨-, h0, h1⟩ := isStationary_stationaryVector hp isStrategy_allC
  set v := stationaryVector p ![1, 1, 1, 1]
  simp only [Fin.sum_univ_four] at h1
  have e : longRunPayoff R S T P p ![1, 1, 1, 1] = v 0 * R + v 1 * S + v 2 * T + v 3 * P := by
    simp [longRunPayoff, v, dotProduct, Fin.sum_univ_four, payoffX]
  have hgap : T - (v 0 * R + v 1 * S + v 2 * T + v 3 * P) =
      (T - R) * v 0 + (T - S) * v 1 + (T - P) * v 3 := by
    linear_combination (-T) * h1
  rw [e, ← sub_nonneg, hgap]
  exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hR) (h0 0))
    (mul_nonneg (sub_nonneg.mpr hS) (h0 1))) (mul_nonneg (sub_nonneg.mpr hP) (h0 3))

/- The three best responses to unconditional cooperation. -/
example {R S T P : ℝ} (hR : R ≤ T) (hS : S ≤ T) (hP : P ≤ T) :
    IsMaxOn (fun p => longRunPayoff R S T P p ![1, 1, 1, 1]) {p | IsStrategy p} ![0, 0, 0, 0] ∧
    IsMaxOn (fun p => longRunPayoff R S T P p ![1, 1, 1, 1]) {p | IsStrategy p}
      ![1 / 2, 0, 0, 0] ∧
    IsMaxOn (fun p => longRunPayoff R S T P p ![1, 1, 1, 1]) {p | IsStrategy p}
      ![1 / 2, 0, 0, 1 / 2] := by
  refine ⟨isMaxOn_iff.mpr fun p hp => ?_, isMaxOn_iff.mpr fun p hp => ?_,
    isMaxOn_iff.mpr fun p hp => ?_⟩
  · rw [(longRunPayoff_allC (a := 0) (b := 0) (by norm_num) (by norm_num) (by norm_num)).2]
    exact longRunPayoff_allC_le hR hS hP hp
  · rw [(longRunPayoff_allC (a := 1 / 2) (b := 0) (by norm_num) (by norm_num)
      (by norm_num)).2]
    exact longRunPayoff_allC_le hR hS hP hp
  · rw [(longRunPayoff_allC (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num)).2]
    exact longRunPayoff_allC_le hR hS hP hp

/- Unconditional defection earns the ratio `a / ā` of the constant terms. -/
example {R S T P : ℝ} {q : Fin 4 → ℝ} (hq : IsStrategy q) (h : -q 1 + q 3 + 1 ≠ 0) :
    longRunPayoff R S T P ![0, 0, 0, 0] q = (-P * q 1 + P + T * q 3) / (-q 1 + q 3 + 1) := by
  have hp : IsStrategy ![0, 0, 0, 0] := isStrategy_of_mem fun i => by fin_cases i <;> norm_num
  have hden : payoffDenominator q ![0, 0, 0, 0] = -q 1 + q 3 + 1 := by
    simp [payoffDenominator, quadraticForm, denominatorA]
  have hnum : payoffNumerator R S T P q ![0, 0, 0, 0] = -P * q 1 + P + T * q 3 := by
    simp [payoffNumerator, quadraticForm, numeratorA]
  rw [longRunPayoff_eq_div hp hq (by rw [hden]; exact h), hden, hnum]

/- Two uniformly random players earn the mean stage payoff. -/
example {R S T P : ℝ} :
    longRunPayoff R S T P ![1 / 2, 1 / 2, 1 / 2, 1 / 2] ![1 / 2, 1 / 2, 1 / 2, 1 / 2] =
      (R + S + T + P) / 4 := by
  have hp : IsStrategy ![1 / 2, 1 / 2, 1 / 2, 1 / 2] :=
    isStrategy_of_mem fun i => by fin_cases i <;> norm_num
  have hden : payoffDenominator ![1 / 2, 1 / 2, 1 / 2, 1 / 2] ![1 / 2, 1 / 2, 1 / 2, 1 / 2] =
      1 := by
    simp [payoffDenominator, quadraticForm, denominatorQ, denominatorC, denominatorA,
      dotProduct, mulVec, Fin.sum_univ_four]
    norm_num
  rw [longRunPayoff_eq_div hp hp (by rw [hden]; norm_num), hden, div_one]
  simp [payoffNumerator, quadraticForm, numeratorQ, numeratorC, numeratorA, dotProduct, mulVec,
    Fin.sum_univ_four]
  ring

/- Repeating one's own last move makes the denominator vanish against every `q`. -/
private theorem payoffDenominator_repeat (q : Fin 4 → ℝ) :
    payoffDenominator q ![1, 1, 0, 0] = 0 := by
  simp [payoffDenominator, quadraticForm, denominatorQ, denominatorC, denominatorA, dotProduct,
    mulVec, Fin.sum_univ_four]
  ring

/- So its outcome chain never has a unique stationary distribution. -/
example {q : Fin 4 → ℝ} (hq : IsStrategy q) :
    ¬ ∃! v, IsStationary (markovMatrix ![1, 1, 0, 0] q) v := by
  have hp : IsStrategy ![1, 1, 0, 0] := isStrategy_of_mem fun i => by fin_cases i <;> norm_num
  rw [← payoffDenominator_ne_zero_iff hp hq, payoffDenominator_repeat, ne_eq, not_not]

/- The vertices `{0, 1}⁴` are candidates. -/
example {R S T P : ℝ} {N : ℕ} (qs : Fin N → Fin 4 → ℝ) :
    ![1, 0, 1, 0] ∈ candidateSet R S T P qs :=
  ⟨isStrategy_of_mem fun i => by fin_cases i <;> norm_num, Or.inr fun j => by fin_cases j <;> simp⟩

/- A point outside `[0, 1]⁴` is no candidate. -/
example {R S T P : ℝ} {N : ℕ} (qs : Fin N → Fin 4 → ℝ) :
    ![2, 0, 0, 0] ∉ candidateSet R S T P qs := fun h => by
  have := (h.1 0).2
  norm_num at this

end DomainsTest.Biology.Ecology.MemoryOneQuadraticRatio
