/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Actuarial.EndowmentAnnuityDue
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Whole-life insurance and the annuity-due

For a positive discount factor, summability of the annuity-due series is the only convergence
assumption. The discounted survival payment then tends to zero, and the discounted death
payments are summable because each is a difference of consecutive annuity terms, with the
first term multiplied by the discount factor. Taking limits in the endowment identity gives
the whole-life identity without dividing by the interest rate.

## Reference

E. A. Valdez, *Annuities*, STT 455, Michigan State University (2014), slides 6 and 8
([whole-life annuity-due and its relationship to insurance](https://users.math.msu.edu/users/valdezea/stt455f14/STT455Weeks9to11-F2014.pdf#page=6)).
-/

public section

namespace Actuarial

open Finset Filter MeasureTheory
open scoped NNReal Topology

/-- **Whole-life insurance and the annuity-due.** Let `T` be a measurable nonnegative lifetime
under a probability measure `P`, with `S k = P(T > k)` and `S 0 = 1`. Let `v > 0` be the
one-year discount factor. Suppose the annuity terms `v^k * S k` are summable over `k : ℕ`.
As the term `n` tends to infinity, the expected present value of a unit paid at `k + 1` on
`k < T ≤ k + 1`, for `k < n`, tends to `A = ∑' k, v^(k+1) * (S k - S (k+1))`. The expected
present value of a unit paid at each `k < n` on `T > k` tends to `a = ∑' k, v^k * S k`.
These limits satisfy `A = 1 - (1 - v) * a`.

Source: E. A. Valdez, *Annuities*, STT 455 (2014), slides 6 and 8, for the annuity series and
insurance identity. The convergence of the finite expected values from annuity summability
alone is derived here. -/
theorem wholeLife_annuityDue_identity {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {T : Ω → ℝ≥0} (hT : Measurable T)
    (v : ℝ) (hv : 0 < v) (h₀ : P.real {ω | 0 < T ω} = 1) :
    let S (k : ℕ) := P.real {ω | (k : ℝ≥0) < T ω}
    let due (k : ℕ) := v ^ k * S k
    let death (k : ℕ) := v ^ (k + 1) * (S k - S (k + 1))
    Summable due →
      Tendsto (fun n => ∫ ω, ∑ k ∈ range n,
        {x | (k : ℝ≥0) < T x ∧ T x ≤ ((k + 1 : ℕ) : ℝ≥0)}.indicator
          (fun _ ↦ v ^ (k + 1)) ω ∂P) atTop (𝓝 (∑' k, death k)) ∧
      Tendsto (fun n => lifeAnnuityValue P (range n) (fun k ↦ (k : ℝ≥0))
        (fun _ ↦ 1) (fun k ↦ v ^ k) T) atTop (𝓝 (∑' k, due k)) ∧
      ∑' k, death k = 1 - (1 - v) * ∑' k, due k := by
  intro S due death hDue
  have hShift : Summable (fun k : ℕ ↦ due (k + 1)) := (summable_nat_add_iff 1).2 hDue
  have hDeath : Summable death := by
    refine ((hDue.mul_left v).sub hShift).congr fun k ↦ ?_
    change v * (v ^ k * S k) - v ^ (k + 1) * S (k + 1) = v ^ (k + 1) * (S k - S (k + 1))
    rw [pow_succ]
    ring
  have hMaturity : Tendsto due atTop (𝓝 0) := hDue.tendsto_atTop_zero
  have finiteId := fun n => endowment_annuityDue_identity P hT n v hv h₀
  have hd := hDeath.hasSum.tendsto_sum_nat
  have ha := hDue.hasSum.tendsto_sum_nat
  refine ⟨hd.congr (fun n => (finiteId n).1.symm),
    ha.congr (fun n => (finiteId n).2.2.1.symm), ?_⟩
  have hlim := hd.add hMaturity
  rw [add_zero] at hlim
  apply tendsto_nhds_unique hlim
  have hr := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := 1 - v)).mul ha)
  apply hr.congr
  intro n
  obtain ⟨hD, hB, hA, h⟩ := finiteId n
  rw [hD, hB, hA] at h
  exact h.symm

end Actuarial
