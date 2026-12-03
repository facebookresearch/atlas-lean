/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.RieszMarkovKakutani.SignedReal
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Recovering the two-point signed measure from an evaluation difference

Start with F(f)=f(0)−f(1) on the actual continuous-function space of discrete Fin2.
Its signed Riesz inverse has singleton values1 and−1 and total variation mass2,
even though F of the constant one is zero.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace MathlibExtTest.SignedTwoPointInverse

private abbrev X := Fin 2
local instance : TopologicalSpace X := ⊥
local instance : DiscreteTopology X := ⟨rfl⟩
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

private def functional : StrongDual ℝ C(X, ℝ) :=
  ContinuousMap.evalCLM ℝ (0 : X) - ContinuousMap.evalCLM ℝ (1 : X)

private theorem functional_apply (f : C(X, ℝ)) : functional f = f 0 - f 1 := rfl

private def spike (a : X) : C(X, ℝ) :=
  ⟨fun x => if x = a then 1 else 0, continuous_of_discreteTopology⟩

private def signFunction : C(X, ℝ) :=
  ⟨fun x => if x = 0 then 1 else -1, continuous_of_discreteTopology⟩

private theorem norm_signFunction : ‖signFunction‖ = 1 := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le (f := signFunction) (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro x
    by_cases hx : x = 0 <;> simp [signFunction, hx]
  · simpa [signFunction] using signFunction.norm_coe_le_norm (0 : X)

private theorem functional_signFunction : functional signFunction = 2 := by
  norm_num [functional_apply, signFunction]

private theorem norm_functional : ‖functional‖ = 2 := by
  apply le_antisymm
  · apply functional.opNorm_le_bound (by norm_num : (0 : ℝ) ≤ 2)
    intro f
    rw [functional_apply]
    calc
      ‖f 0 - f 1‖ ≤ ‖f 0‖ + ‖f 1‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm 0) (f.norm_coe_le_norm 1)
      _ = 2 * ‖f‖ := by ring
  · have h := functional.le_opNorm signFunction
    rw [functional_signFunction, norm_signFunction] at h
    simpa using h

private def representedMeasure : MathlibExt.MeasureTheory.RegularSignedMeasure X :=
  MathlibExt.MeasureTheory.signedRieszMeasure functional

private theorem signed_integral_spike (s : SignedMeasure X) (a : X) :
    (∫ᵛ x, spike a x ∂<•s) = s ({a} : Set X) := by
  let _ : IsFiniteMeasure s.variation := SignedMeasure.isFiniteMeasure_variation s
  have hfun : (fun x : X => spike a x) =
      ({a} : Set X).indicator (fun _ => (1 : ℝ)) := by
    funext x
    simp [spike, Set.indicator, Set.mem_singleton_iff]
  rw [hfun]
  have h := VectorMeasure.integral_indicator_const
    (μ := s) (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
    (1 : ℝ) (measurableSet_singleton a)
  change (∫ᵛ x, ({a} : Set X).indicator (fun _ => (1 : ℝ)) x ∂<•s) =
    s ({a} : Set X) • (1 : ℝ) at h
  simpa only [smul_eq_mul, mul_one] using h

private theorem representedMeasure_singleton (a : X) :
    (representedMeasure : SignedMeasure X) ({a} : Set X) = functional (spike a) := by
  have h := congrArg (fun L : StrongDual ℝ C(X, ℝ) => L (spike a))
    (MathlibExt.MeasureTheory.signedIntegralDual_signedRieszMeasure functional)
  change MathlibExt.MeasureTheory.RegularSignedMeasure.signedIntegralDual
    representedMeasure (spike a) = functional (spike a) at h
  rw [MathlibExt.MeasureTheory.RegularSignedMeasure.signedIntegralDual_apply,
    signed_integral_spike] at h
  exact h

example : functional (1 : C(X, ℝ)) = 0 := by
  simp [functional_apply]

example :
    (representedMeasure : SignedMeasure X) ({(0 : X)} : Set X) = 1 ∧
    (representedMeasure : SignedMeasure X) ({(1 : X)} : Set X) = -1 := by
  constructor <;> rw [representedMeasure_singleton] <;>
    norm_num [functional_apply, spike]

example : (representedMeasure : SignedMeasure X).totalVariation.real Set.univ = 2 := by
  have h := MathlibExt.MeasureTheory.totalVariation_signedRieszMeasure functional
  change (representedMeasure : SignedMeasure X).totalVariation.real Set.univ = ‖functional‖ at h
  exact h.trans norm_functional

end MathlibExtTest.SignedTwoPointInverse
