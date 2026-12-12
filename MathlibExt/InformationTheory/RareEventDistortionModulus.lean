/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas

namespace InformationTheory

open Set MeasureTheory Filter
open scoped ENNReal Topology

/-- **Worst distortion on rare events.** For a nonnegative integrable cost, take the supremum
of its restricted expectations over events of probability at most $\delta$. This supremum
vanishes as $\delta$ tends to zero. For every cutoff $b \in [0,\infty]$, it is bounded by
$b\delta$ plus the expectation restricted to the event where the cost exceeds $b$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §25.1, Lemma 25.4 and its proof, p. 497, for the limit over events
determined by the random variable and the estimate at positive finite cutoffs. Here the limit
and bound are proved for all measurable events of an arbitrary measure and nonnegative costs
of finite integral; the cutoff may also be zero or infinity.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem rare_event_distortion_modulus {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Ω → ℝ≥0∞) (hU : Measurable U) (hfin : ∫⁻ x, U x ∂P ≠ ⊤) :
    let g := fun δ : ℝ≥0∞ => ⨆ (H : Set Ω) (_ : MeasurableSet H) (_ : P H ≤ δ), ∫⁻ x in H, U x ∂P
    (∀ δ b, g δ ≤ b*δ + ∫⁻ x in {x | b < U x}, U x ∂P) ∧ Tendsto g (𝓝 0) (𝓝 0) := by
  classical
  constructor
  · intro δ b
    refine iSup_le fun H => iSup_le fun _ => iSup_le fun hδ => ?_
    let S := {x | b < U x}
    have hs : MeasurableSet S := measurableSet_lt measurable_const hU
    calc (∫⁻ x in H, U x ∂P) ≤ ∫⁻ x in H, b + S.indicator U x ∂P := by
            apply lintegral_mono; intro x; by_cases h : x ∈ S
            · simp [h]
            · simpa [h] using (le_of_not_gt h : U x ≤ b)
         _ = b * P H + ∫⁻ x in H, S.indicator U x ∂P := by
            rw [lintegral_add_left measurable_const, setLIntegral_const]
         _ ≤ b*δ + ∫⁻ x in S, U x ∂P := by
            rw [← lintegral_indicator hs]; exact add_le_add (by gcongr)
              (lintegral_mono' Measure.restrict_le_self le_rfl)
  · simp only [ENNReal.nhds_zero, tendsto_iInf, tendsto_principal, mem_Iio, ← pos_iff_ne_zero]
    intro ε hε
    obtain ⟨η,hη,hηε⟩ := exists_between hε
    obtain ⟨δ,hδ,h⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin hη.ne'
    simp only [pos_iff_ne_zero]
    rw [← ENNReal.nhds_zero]
    filter_upwards [eventually_lt_nhds hδ] with t ht
    exact lt_of_le_of_lt (iSup_le fun H => iSup_le fun _ => iSup_le fun hH =>
      (h H (lt_of_le_of_lt hH ht)).le) hηε

end InformationTheory
