/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.HellingerDistance
public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Measurability of the Hellinger distance between kernels

For finite kernels `κ` and `η` from `α` to `β`, the map `a ↦ d_Hell(κ a, η a)` is measurable
when `α` is countable or `β` is countably generated
(`MathlibExt.Probability.HellingerDistance.measurable_hellingerDist_kernel`, an API lemma with a
`--` comment).

## Implementation notes

The Hellinger distance of `κ a` and `η a` is defined through the Radon–Nikodym derivatives of the
two measures with respect to `κ a + η a`. Mathlib's kernel Radon–Nikodym derivative
`ProbabilityTheory.Kernel.rnDeriv` gives versions that are jointly measurable and agree almost
everywhere with these derivatives, so the distance is the square root of an integral of a jointly
measurable function against the kernel `κ + η`.
-/

@[expose] public section

namespace MathlibExt.Probability.HellingerDistance

open MeasureTheory ProbabilityTheory

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

-- API lemma, documented by its name: for finite kernels `κ` and `η` from `α` to `β`, with `α`
-- countable or `β` countably generated, the Hellinger distance `a ↦ d_Hell(κ a, η a)` is
-- measurable.
theorem measurable_hellingerDist_kernel [MeasurableSpace.CountableOrCountablyGenerated α β]
    (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    Measurable fun a => hellingerDist (κ a) (η a) := by
  have key : ∀ a, hellingerDist (κ a) (η a) = √((1 / 2 : ℝ) * ∫ x,
      (√((κ.rnDeriv (κ + η) a x).toReal) - √((η.rnDeriv (κ + η) a x).toReal)) ^ 2
        ∂((κ + η) a)) := by
    intro a
    rw [hellingerDist, ← add_apply]
    congr 2
    refine integral_congr_ae ?_
    filter_upwards [κ.rnDeriv_eq_rnDeriv_measure (η := κ + η) (a := a),
      η.rnDeriv_eq_rnDeriv_measure (η := κ + η) (a := a)] with x h1 h2
    rw [h1, h2]
  simp_rw [key]
  have hF : StronglyMeasurable fun p : α × β =>
      (√((κ.rnDeriv (κ + η) p.1 p.2).toReal) - √((η.rnDeriv (κ + η) p.1 p.2).toReal)) ^ 2 :=
    ((((Kernel.measurable_rnDeriv κ (κ + η)).ennreal_toReal.sqrt).sub
      ((Kernel.measurable_rnDeriv η (κ + η)).ennreal_toReal.sqrt)).pow_const 2).stronglyMeasurable
  exact (measurable_const.mul (hF.integral_kernel_prod_right' (κ := κ + η)).measurable).sqrt

end MathlibExt.Probability.HellingerDistance
