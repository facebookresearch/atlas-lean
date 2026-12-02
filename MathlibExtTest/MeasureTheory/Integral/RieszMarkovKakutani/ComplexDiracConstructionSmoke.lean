/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Integral.RieszMarkovKakutani.Complex
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complex Riesz construction from a nonreal evaluation functional

On discrete Fin2, the functional f↦(2+i)f(0) represents the actual Dirac vector measure
of mass 2+i at 0. Continuous indicators identify its measure on every measurable set.
Nonreal integrands and scalar multiplication distinguish complex linearity from conjugation.
The zero functional and the empty compact space exercise the boundary cases.
-/

noncomputable section
open scoped Classical
open MeasureTheory
open MathlibExt.MeasureTheory
open MathlibExt.MeasureTheory.Function
open MathlibExt.MeasureTheory.VectorMeasure

namespace MathlibExtTest.ComplexDiracConstruction

private abbrev X := Fin 2
local instance : TopologicalSpace X := ⊥
local instance : DiscreteTopology X := ⟨rfl⟩
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

private def functional : StrongDual ℂ C(X, ℂ) :=
  (2 + Complex.I) • ContinuousMap.evalCLM ℂ (0 : X)

private theorem functional_apply (f : C(X, ℂ)) :
    functional f = (2 + Complex.I) * f 0 := rfl

private def representedMeasure : RegularComplexMeasure X :=
  complexRieszMeasure functional

private def continuousIndicator (s : Set X) : C(X, ℂ) := by
  classical
  exact ⟨fun x => if x ∈ s then 1 else 0, continuous_of_discreteTopology⟩

private theorem inclusion_indicator (s : Set X) (hs : MeasurableSet s) :
    BoundedMeasurableFunction.ofContinuousMap (continuousIndicator s) =
      BoundedMeasurableFunction.indicator s hs := by
  classical
  apply Subtype.ext
  apply lp.ext
  funext x
  simp [BoundedMeasurableFunction.ofContinuousMap_apply,
    BoundedMeasurableFunction.indicator, BoundedMeasurableFunction.indicatorConst_apply,
    continuousIndicator, Set.indicator]

private theorem representedMeasure_apply (s : Set X) (hs : MeasurableSet s) :
    (representedMeasure : ComplexMeasure X) s =
      if (0 : X) ∈ s then 2 + Complex.I else 0 := by
  classical
  have h := congrArg (fun L : StrongDual ℂ C(X, ℂ) => L (continuousIndicator s))
    (complexIntegralDual_complexRieszMeasure functional)
  change complexIntegralDual representedMeasure (continuousIndicator s) =
    functional (continuousIndicator s) at h
  rw [complexIntegralDual_apply, inclusion_indicator s hs, complexIntegral_indicator] at h
  simpa [functional_apply, continuousIndicator, mul_ite] using h

example : functional (1 : C(X, ℂ)) = 2 + Complex.I := by
  simp [functional_apply]

example : (representedMeasure : ComplexMeasure X) =
    VectorMeasure.dirac (0 : X) (2 + Complex.I) := by
  classical
  apply VectorMeasure.ext
  intro s hs
  rw [representedMeasure_apply s hs]
  by_cases hx : (0 : X) ∈ s
  · rw [ite_eq_left hx, MeasureTheory.VectorMeasure.dirac_apply_of_mem
      (x := (0 : X)) (v := (2 + Complex.I : ℂ)) (s := s) hs hx]
  · rw [ite_eq_right hx, MeasureTheory.VectorMeasure.dirac_apply_of_notMem
      (x := (0 : X)) (v := (2 + Complex.I : ℂ)) (s := s) hx]

example :
    (representedMeasure : ComplexMeasure X) ({(0 : X)} : Set X) = 2 + Complex.I ∧
    (representedMeasure : ComplexMeasure X) ({(1 : X)} : Set X) = 0 := by
  constructor
  · simpa using representedMeasure_apply ({(0 : X)} : Set X) (measurableSet_singleton (0 : X))
  · rw [representedMeasure_apply ({(1 : X)} : Set X) (measurableSet_singleton (1 : X))]
    norm_num

example : complexIntegral (representedMeasure : ComplexMeasure X)
    (BoundedMeasurableFunction.indicatorConst ({(0 : X)} : Set X)
      (measurableSet_singleton _) Complex.I) = -1 + 2 * Complex.I := by
  have hmass : (representedMeasure : ComplexMeasure X) ({(0 : X)} : Set X) =
      2 + Complex.I := by
    simpa using representedMeasure_apply ({(0 : X)} : Set X) (measurableSet_singleton (0 : X))
  rw [complexIntegral_indicatorConst, hmass, mul_add, Complex.I_mul_I]
  ring

example :
    (((complexIntegralEquiv (X := X)).symm (Complex.I • functional) :
      RegularComplexMeasure X) : ComplexMeasure X) ({(0 : X)} : Set X) =
        -1 + 2 * Complex.I := by
  rw [complexIntegralEquiv_symm_apply, complexRieszMeasure_smul]
  change Complex.I * (representedMeasure : ComplexMeasure X) ({(0 : X)} : Set X) = _
  have hmass : (representedMeasure : ComplexMeasure X) ({(0 : X)} : Set X) =
      2 + Complex.I := by
    simpa using representedMeasure_apply ({(0 : X)} : Set X) (measurableSet_singleton (0 : X))
  rw [hmass, mul_add, Complex.I_mul_I]
  ring

example : complexRieszMeasure (0 : StrongDual ℂ C(X, ℂ)) = 0 := by
  simpa only [complexIntegralEquiv_symm_apply] using
    (complexIntegralEquiv (X := X)).symm.map_zero

end MathlibExtTest.ComplexDiracConstruction

namespace MathlibExtTest.ComplexRieszEmptySpace

private abbrev X := Fin 0
local instance : TopologicalSpace X := ⊥
local instance : DiscreteTopology X := ⟨rfl⟩
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

example (Λ : StrongDual ℂ C(X, ℂ)) : complexRieszMeasure Λ = 0 := by
  have hzero : Λ = 0 := by
    apply ContinuousLinearMap.ext
    intro f
    have hf : f = 0 := ContinuousMap.ext fun x => Fin.elim0 x
    rw [hf]
    exact map_zero Λ
  rw [hzero]
  simpa only [complexIntegralEquiv_symm_apply] using
    (complexIntegralEquiv (X := X)).symm.map_zero

end MathlibExtTest.ComplexRieszEmptySpace
