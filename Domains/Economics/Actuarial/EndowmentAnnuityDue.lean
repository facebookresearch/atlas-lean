/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Actuarial.LastSurvivorAnnuity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Ring

/-!
# Endowment insurance and the annuity-due identity

For a measurable nonnegative lifetime `T` under a probability measure with `P(T > 0) = 1`,
consider an integer term `n ≥ 0` and a one-year discount factor `v > 0`. A unit death benefit
paid at the end of year `k + 1` covers `k < T ≤ k + 1`, for `k < n`; only `T > n` earns the
unit survivor benefit at date `n`. The annuity-due pays a unit at each `k < n` with `T > k`.
The expected present value of the endowment (death plus survivor benefits) is
`1 - (1 - v) * a`, where `a` is the expected present value of the annuity-due. The identity
includes the zero term and does not divide by `1 - v`, so it applies at `v = 1`.

## References

E. A. Valdez, *Annuities*, STT 455 Actuarial Models lecture slides, Michigan State University,
Fall 2014, slides 10–11 (temporary life annuity-due and its relationship to endowment insurance).
<https://users.math.msu.edu/users/valdezea/stt455f14/STT455Weeks9to11-F2014.pdf>
-/

public section

namespace Actuarial

open Finset MeasureTheory
open scoped NNReal

/-- **Endowment insurance and the annuity-due identity.** Let `T` be a measurable nonnegative
lifetime under the probability measure `P`, with `S k = P(T > k)` and `S 0 = 1`. For a natural
term `n` and one-year discount factor `v > 0`, the expected present value `A` of unit death
benefits paid at `k + 1` on `k < T ≤ k + 1`, for `k < n`, is `∑ k < n, v^(k+1) * (S k - S (k+1))`.
The unit survivor benefit at `n` is paid only on `T > n` and has expected present value
`B = v^n * S n`. The annuity-due pays one unit at each `k < n` on `T > k` and has expected
present value `a = ∑ k < n, v^k * S k`. Then `A + B = 1 - (1 - v) * a`.
At `n = 0` the two finite sums are empty and only the survivor benefit remains. The formula
also applies at `v = 1`. See E. A. Valdez, *Annuities*, slides 10–11. -/
theorem endowment_annuityDue_identity {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {T : Ω → ℝ≥0} (hT : Measurable T)
    (n : ℕ) (v : ℝ) (_hv : 0 < v) (h₀ : P.real {ω | 0 < T ω} = 1) :
    let S (k : ℕ) := P.real {ω | (k : ℝ≥0) < T ω}
    let A : ℝ := ∫ ω, ∑ k ∈ range n,
      {x | (k : ℝ≥0) < T x ∧ T x ≤ ((k + 1 : ℕ) : ℝ≥0)}.indicator (fun _ ↦ v ^ (k + 1)) ω ∂P
    let B : ℝ := ∫ ω, {x | (n : ℝ≥0) < T x}.indicator (fun _ ↦ v ^ n) ω ∂P
    let a := lifeAnnuityValue P (range n) (fun k ↦ (k : ℝ≥0)) (fun _ ↦ 1) (fun k ↦ v ^ k) T
    A = (∑ k ∈ range n, v ^ (k + 1) * (S k - S (k + 1))) ∧
      B = v ^ n * S n ∧ a = (∑ k ∈ range n, v ^ k * S k) ∧ A + B = 1 - (1 - v) * a := by
  intro S A B a
  have hS₀ : S 0 = 1 := by simpa only [S, Nat.cast_zero] using h₀
  have htail (k : ℕ) : MeasurableSet {ω | (k : ℝ≥0) < T ω} := hT measurableSet_Ioi
  have hdeath (k : ℕ) :
      {ω | (k : ℝ≥0) < T ω ∧ T ω ≤ ((k + 1 : ℕ) : ℝ≥0)} =
        {ω | (k : ℝ≥0) < T ω} \ {ω | ((k + 1 : ℕ) : ℝ≥0) < T ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
  have hmeas (k : ℕ) : MeasurableSet {ω | (k : ℝ≥0) < T ω ∧ T ω ≤ ((k + 1 : ℕ) : ℝ≥0)} := by
    rw [hdeath k]
    exact (htail k).diff (htail (k + 1))
  have hA : A = ∑ k ∈ range n, v ^ (k + 1) * (S k - S (k + 1)) := by
    dsimp only [A]
    rw [integral_finsetSum (range n) fun k _ ↦ (integrable_const _).indicator (hmeas k)]
    refine sum_congr rfl fun k _ ↦ ?_
    have hsub : {ω | ((k + 1 : ℕ) : ℝ≥0) < T ω} ⊆ {ω | (k : ℝ≥0) < T ω} := by
      intro ω hω
      exact (Nat.cast_le.mpr (Nat.le_succ k)).trans_lt hω
    rw [integral_indicator_const _ (hmeas k), hdeath k, measureReal_sdiff hsub (htail (k + 1)),
      smul_eq_mul, mul_comm]
  have hB : B = v ^ n * S n := by
    dsimp only [B, S]
    rw [integral_indicator_const _ (htail n), smul_eq_mul, mul_comm]
  have ha : a = ∑ k ∈ range n, v ^ k * S k := by
    simpa only [a, S, mul_one] using lifeAnnuityValue_eq_sum P (range n)
      (fun k ↦ (k : ℝ≥0)) (fun _ ↦ 1) (fun k ↦ v ^ k) hT
  refine ⟨hA, hB, ha, ?_⟩
  rw [hA, hB, ha]
  calc
    (∑ k ∈ range n, v ^ (k + 1) * (S k - S (k + 1))) + v ^ n * S n =
        (∑ k ∈ range n,
          ((v - 1) * (v ^ k * S k) + (v ^ k * S k - v ^ (k + 1) * S (k + 1)))) + v ^ n * S n := by
      congr 1
      exact sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
    _ = 1 - (1 - v) * (∑ k ∈ range n, v ^ k * S k) := by
      rw [sum_add_distrib, ← mul_sum, sum_range_sub' (fun k ↦ v ^ k * S k)]
      simp only [pow_zero, one_mul, hS₀]
      ring

end Actuarial
