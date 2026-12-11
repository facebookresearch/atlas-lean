/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Finite measures determined by averages of translates

A compactly supported continuous test has a continuous translation average under any finite
measure. Almost-everywhere equality of those averages therefore permits evaluation at the origin.
The usual uniqueness theorem for measures tested against compactly supported functions then
applies. The exceptional null set is allowed to depend on the test throughout.
-/

public section

open MeasureTheory Set Filter
open scoped CompactlySupported BoundedContinuousFunction Topology

namespace MeasureTheory.Measure

private lemma continuous_translate_average (μ : Measure ℝ) [IsFiniteMeasure μ] (f : C_c(ℝ, ℝ)) :
    Continuous (fun x : ℝ ↦ ∫ t, f (x + t) ∂μ) := by
  exact continuous_of_dominated
    (fun x ↦ (f.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    (fun x ↦ Eventually.of_forall fun t ↦ f.toBoundedContinuousFunction.norm_coe_le_norm (x + t))
    (integrable_const _) (Eventually.of_forall fun t ↦
      f.continuous.comp (continuous_id.add continuous_const))

/-- **Almost-everywhere translation averages determine a finite Borel measure.**
Two finite Borel measures on $\mathbb R$ are equal exactly when for every compactly supported
continuous real $f$, the functions $x\mapsto\int f(x+t)\,d\mu(t)$ and
$x\mapsto\int f(x+t)\,d\nu(t)$ agree Lebesgue-almost everywhere. No common exceptional set
for all tests is required.

Source: derived here using uniqueness of regular measures from compactly supported continuous
tests. A question about the identity averaging operator is posed as an exercise in Richard F.
Bass, *Real Analysis for Graduate Students*, version 5.0, §15.5, Exercise 15.10, p. 156,
https://bass.math.uconn.edu/. -/
theorem eq_iff_ae_translate_averages (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ = ν ↔ ∀ f : C_c(ℝ, ℝ),
      (fun x ↦ ∫ t, f (x + t) ∂μ) =ᵐ[volume] fun x ↦ ∫ t, f (x + t) ∂ν := by
  constructor
  · rintro rfl f
    exact EventuallyEq.rfl
  · intro h
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    have he := ((continuous_translate_average μ f).ae_eq_iff_eq volume
      (continuous_translate_average ν f)).mp (h f)
    simpa using congrFun he 0

/-- **An averaging measure fixing bounded integrable functions has unit mass at zero.**
Let $\mu$ be a finite Borel measure on the real line. Suppose that for every bounded Lebesgue
integrable real $f$, the equality $f(x)=\int f(x+t)\,d\mu(t)$ holds for Lebesgue-almost every
$x$. Then $\mu(\{0\})=1$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §15.5, Exercise 15.10, p. 156, https://bass.math.uconn.edu/. The hint on p. 441
tests shrinking intervals and takes limits outside the exceptional sets. Here the conclusion
follows instead from uniqueness of the measure against compactly supported continuous tests. -/
theorem mass_zero_eq_one_of_ae_translate_identity (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : ∀ f : ℝ → ℝ, (∃ B : ℝ, ∀ x, |f x| ≤ B) → Integrable f volume →
      f =ᵐ[volume] fun x ↦ ∫ t, f (x + t) ∂μ) : μ {0} = 1 := by
  have he : μ = dirac 0 := by
    apply (eq_iff_ae_translate_averages μ (dirac 0)).mpr
    intro f
    have hfix := h f ⟨_, f.toBoundedContinuousFunction.norm_coe_le_norm⟩
      (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
    filter_upwards [hfix] with x hx
    simpa using hx.symm
  simp [he]

end MeasureTheory.Measure
