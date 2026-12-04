/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import MathlibExt.Geometry.Manifold.Instances.RiemannSphere

@[expose] public section

open scoped Manifold ContDiff
open RiemannSphere

namespace MathlibExtTest.Geometry.Manifold.Instances.RiemannSphere

/-! The Riemann sphere is a compact, connected, Hausdorff, second-countable analytic complex
manifold. -/

example : IsManifold 𝓘(ℂ) ω (OnePoint ℂ) := inferInstance
example : CompactSpace (OnePoint ℂ) := inferInstance
example : ConnectedSpace (OnePoint ℂ) := inferInstance
example : T2Space (OnePoint ℂ) := inferInstance
example : SecondCountableTopology (OnePoint ℂ) := inferInstance

/-! Charts: the chart at `∞` is `z ↦ z⁻¹`, with inverse sending `0` to `∞`. -/

example : chartAt ℂ (OnePoint.infty : OnePoint ℂ) ((2 : ℂ) : OnePoint ℂ) = 2⁻¹ := by simp
example : extChartAt 𝓘(ℂ) (OnePoint.infty : OnePoint ℂ) ((2 : ℂ) : OnePoint ℂ) = 2⁻¹ := by simp
example : (extChartAt 𝓘(ℂ) (OnePoint.infty : OnePoint ℂ)).symm 0 = OnePoint.infty := by simp
example : (extChartAt 𝓘(ℂ) (OnePoint.infty : OnePoint ℂ)).symm 2 = ((2⁻¹ : ℂ) : OnePoint ℂ) := by
  simp [OnePoint.invCoe_of_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0)]
example : extChartAt 𝓘(ℂ) ((5 : ℂ) : OnePoint ℂ) ((3 : ℂ) : OnePoint ℂ) = 3 := by simp
example : ((0 : ℂ) : OnePoint ℂ) ∉ (chartAt ℂ (OnePoint.infty : OnePoint ℂ)).source := by simp
example : (OnePoint.infty : OnePoint ℂ) ∉ (chartAt ℂ ((1 : ℂ) : OnePoint ℂ)).source := by simp

/-! Analytic maps: the inclusion, and `z ↦ ↑(z ^ 2)`. -/

example : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω ((↑) : ℂ → OnePoint ℂ) := contMDiff_coe

example : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : ℂ ↦ ((z ^ 2 : ℂ) : OnePoint ℂ)) :=
  contMDiff_coe.comp (contDiff_id.pow 2).contMDiff

example : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω OnePoint.invCoe := contMDiff_invCoe

/-! The inversion of the sphere exchanges `0` and `∞` and is analytic. -/

example :
    inv OnePoint.infty = ((0 : ℂ) : OnePoint ℂ) ∧ inv ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty :=
  ⟨inv_infty, by simp⟩

example : inv ((2 : ℂ) : OnePoint ℂ) = ((2⁻¹ : ℂ) : OnePoint ℂ) := by
  simp [OnePoint.invCoe_of_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0)]

example : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω inv := contMDiff_inv

/-! The global instances coexist with a charted-space structure on `OnePoint ℂ` for another model
space, assumed as a hypothesis: the instances of the Riemann sphere still resolve. -/

example [ChartedSpace (EuclideanSpace ℂ (Fin 1)) (OnePoint ℂ)] (x : OnePoint ℂ) :
    (chartAt ℂ x).source = x.elim {((0 : ℂ) : OnePoint ℂ)}ᶜ fun _ ↦ {OnePoint.infty}ᶜ := by
  induction x using OnePoint.rec <;> rfl

example [ChartedSpace (EuclideanSpace ℂ (Fin 1)) (OnePoint ℂ)] :
    IsManifold 𝓘(ℂ) ω (OnePoint ℂ) := inferInstance

example [ChartedSpace (EuclideanSpace ℂ (Fin 1)) (OnePoint ℂ)] :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω ((↑) : ℂ → OnePoint ℂ) := contMDiff_coe

example [ChartedSpace (EuclideanSpace ℂ (Fin 1)) (OnePoint ℂ)] (x : OnePoint ℂ) :
    x ∈ (chartAt (EuclideanSpace ℂ (Fin 1)) x).source :=
  mem_chart_source _ x

end MathlibExtTest.Geometry.Manifold.Instances.RiemannSphere
