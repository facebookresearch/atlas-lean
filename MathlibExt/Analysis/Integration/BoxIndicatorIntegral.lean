/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.BoxIntegral.Integrability
public import Mathlib.Analysis.BoxIntegral.Partition.Measure

/-!
# Integrating a zero extension on a box

The tagged Riemann integral of a bounded, almost-everywhere continuous zero extension agrees
with the Lebesgue integral of the original function on its measurable domain.
-/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace BoxIntegral

variable {n : ℕ}
local notation "E" => (Fin n → ℝ)

/-- **Tagged box integral of a bounded zero extension.**
Let $K$ be a Lebesgue-measurable subset of the closure of a nondegenerate box in $\mathbb R^n$.
Suppose $f$ is real-valued and bounded on $K$, and its extension by zero from $K$ is continuous
at Lebesgue-almost every point of $\mathbb R^n$. The tagged Riemann integral of this extension
on the box, with tags in the closed cells and weights equal to their volumes, exists and equals
$\int_K f\,dx$ for Lebesgue measure.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Definition
10.5.4, pp. 124–125, defines integration on Jordan measurable sets by zero extension. The
comparison with Lebesgue integration under the stated almost-everywhere continuity hypothesis
is derived here; no Jordan measurability of $K$ is assumed. -/
theorem hasIntegral_indicator_of_aeContinuous {K : Set E} (hK : MeasurableSet K) {I : Box (Fin n)}
    (hsub : K ⊆ Box.Icc I) {f : E → ℝ} (hbd : ∃ C : ℝ, ∀ x ∈ K, ‖f x‖ ≤ C)
    (hae : ∀ᵐ x ∂volume, ContinuousAt (K.indicator f) x) :
    HasIntegral I IntegrationParams.Riemann (K.indicator f) BoxAdditiveMap.volume
      (∫ x in K, f x) := by
  obtain ⟨C, hC⟩ := hbd
  have hi := AEContinuous.hasBoxIntegral (I := I) (volume : Measure E) (f := K.indicator f)
    (show ∃ C' : ℝ, ∀ x ∈ Box.Icc I, ‖K.indicator f x‖ ≤ C' from ⟨max 0 C, by
      intro x _; by_cases hx : x ∈ K
      · simpa only [indicator_of_mem hx] using (hC x hx).trans (le_max_right 0 C)
      · simp [indicator_of_notMem hx]⟩) hae IntegrationParams.Riemann
  have eq_int : (∫ x in I, K.indicator f x) = ∫ x in K, f x := by
    rw [setIntegral_congr_set I.coe_ae_eq_Icc, integral_indicator hK,
      Measure.restrict_restrict_of_subset hsub]
  rw [← eq_int]
  exact hi

end BoxIntegral
