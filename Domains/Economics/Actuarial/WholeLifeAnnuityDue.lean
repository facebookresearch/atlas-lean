/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Actuarial.EndowmentAnnuityDue
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Whole-life insurance and the annuity-due

Take the limit of the finite-term identity, including its terminal survival payment. The
annuity and death payments are required to be summable, and the discounted survival payment
must tend to zero. There is no division by the interest rate.

## Reference

E. A. Valdez, *Annuities*, STT 455, Michigan State University (2014), slides 6 and 8
([whole-life annuity-due and its relationship to insurance](https://users.math.msu.edu/users/valdezea/stt455f14/STT455Weeks9to11-F2014.pdf#page=6)).
-/

public section

namespace Actuarial

open Finset Filter MeasureTheory
open scoped NNReal Topology

/-- **Whole-life insurance and the annuity-due.** For a measurable lifetime with strict
survival probabilities `S k = P(T > k)` and `S 0 = 1`, the death benefit paid at the end of
the year of death has limiting value `A`. The annuity paid at the start of every surviving
year has limiting value `a`. If both series are summable and the maturity payment vanishes,
then `A = 1 - (1 - v) * a`, including at `v = 1`. The two convergence statements concern the
finite expected present values, not just formal series. -/
theorem wholeLife_annuityDue_identity {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {T : Ω → ℝ≥0} (hT : Measurable T)
    (v : ℝ) (hv : 0 < v) (h₀ : P.real {ω | 0 < T ω} = 1) :
    let S (k : ℕ) := P.real {ω | (k : ℝ≥0) < T ω}
    let due (k : ℕ) := v ^ k * S k
    let death (k : ℕ) := v ^ (k + 1) * (S k - S (k + 1))
    Summable due → Summable death → Tendsto due atTop (𝓝 0) →
      Tendsto (fun n => ∫ ω, ∑ k ∈ range n,
        {x | (k : ℝ≥0) < T x ∧ T x ≤ ((k + 1 : ℕ) : ℝ≥0)}.indicator
          (fun _ ↦ v ^ (k + 1)) ω ∂P) atTop (𝓝 (∑' k, death k)) ∧
      Tendsto (fun n => lifeAnnuityValue P (range n) (fun k ↦ (k : ℝ≥0))
        (fun _ ↦ 1) (fun k ↦ v ^ k) T) atTop (𝓝 (∑' k, due k)) ∧
      ∑' k, death k = 1 - (1 - v) * ∑' k, due k := by
  intro S due death hDue hDeath hMaturity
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
