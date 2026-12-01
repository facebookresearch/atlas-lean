/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Expectation over an independent pair as an iterated integral

If the measurable random variables `X` and `Y` are independent and `Y` has law `ν`, the
expectation of `F (X ω) (Y ω)` is the outer expectation over `X` of the `ν`-expectation of `F`.

## Main results

* `integral_comp_eq_integral_integral_of_indepFun`: expectation over an independent pair as an
  iterated integral.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-- If the measurable random variables `X` and `Y` are independent and `Y` has law `ν`, the
expectation of `F (X ω) (Y ω)` is the iterated integral: the outer expectation over `X` of
the `ν`-expectation of `F`. The integrand is jointly measurable and uniformly bounded;
independence alone does not justify the identity. -/
theorem integral_comp_eq_integral_integral_of_indepFun {Ω 𝒵 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒵] {μ : Measure Ω} [IsProbabilityMeasure μ] {α : Type*}
    [MeasurableSpace α] {ν : Measure 𝒵} [IsProbabilityMeasure ν] {X : Ω → α} {Y : Ω → 𝒵}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ) (hlaw : μ.map Y = ν)
    {F : α → 𝒵 → ℝ} (hF : Measurable (Function.uncurry F)) {M : ℝ} (hFb : ∀ a z, |F a z| ≤ M) :
    ∫ ω, F (X ω) (Y ω) ∂μ = ∫ ω, ∫ z, F (X ω) z ∂ν ∂μ := by
  have hjoint : μ.map (fun ω => (X ω, Y ω)) = (μ.map X).prod ν := by
    have h := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable
      hY.aemeasurable).mp hind
    rwa [hlaw] at h
  have hFs : StronglyMeasurable (Function.uncurry F) := hF.stronglyMeasurable
  have hXY : AEMeasurable (fun ω => (X ω, Y ω)) μ := (hX.prodMk hY).aemeasurable
  have hint : Integrable (Function.uncurry F) ((μ.map X).prod ν) := by
    apply Integrable.of_bound hFs.aestronglyMeasurable |M|
    filter_upwards with p
    obtain ⟨a, z⟩ := p
    exact (hFb a z).trans (le_abs_self M)
  calc ∫ ω, F (X ω) (Y ω) ∂μ
      = ∫ p, Function.uncurry F p ∂(μ.map fun ω => (X ω, Y ω)) :=
        (integral_map hXY hFs.aestronglyMeasurable).symm
    _ = ∫ p, Function.uncurry F p ∂((μ.map X).prod ν) := by rw [hjoint]
    _ = ∫ x, ∫ z, F x z ∂ν ∂(μ.map X) := integral_prod _ hint
    _ = ∫ ω, ∫ z, F (X ω) z ∂ν ∂μ :=
        integral_map hX.aemeasurable hFs.integral_prod_right.aestronglyMeasurable

end ProbabilityTheory
