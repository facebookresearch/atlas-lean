/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.VariationOfArgument

/-!
# Tests for variation of the argument on a Jordan contour

Checks of `MeromorphicOn.windingNumber_image_eq_zeros_sub_poles` on non-degenerate instances:
the reverse-contour corollary, a single simple zero inside the contour, and a single simple pole
inside the contour.
-/

set_option autoImplicit false

open Complex MeasureTheory Metric Set Topology
open scoped Real

namespace MathlibExtTest.Analysis.Complex.VariationOfArgument

/-- Traversing the contour in reverse gives `P - Z` for the winding number and negates the
logarithmic integral. -/
example {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ} (hf : MeromorphicOn f Ω) {x : ℂ} {γ : Path x x}
    (hγ : γ.IsPiecewiseC1) (hsimple : InjOn γ (Iio 1))
    (hpos : ∀ z ∈ (range γ).inside, windingNumber γ z = 1)
    (hmem : (range γ).inside ∪ range γ ⊆ Ω)
    (hreg : ∀ z ∈ range γ, AnalyticAt ℂ f z ∧ f z ≠ 0) :
    let η := γ.map' (f := f) (fun z hz => (hreg z hz).1.continuousAt.continuousWithinAt)
    let D := (range γ).inside
    let Z := ∑ᶠ z ∈ D, (MeromorphicOn.divisor f Ω)⁺ z
    let P := ∑ᶠ z ∈ D, (MeromorphicOn.divisor f Ω)⁻ z
    windingNumber η.symm 0 = ((P - Z : ℤ) : ℂ) ∧
      (2 * π * I)⁻¹ * ∫ᶜ z in γ.symm, logDeriv f z • ContinuousLinearMap.id ℂ ℂ =
        -(((Z - P : ℤ)) : ℂ) := by
  intro η D Z P
  obtain ⟨h1, h2, -, h4, h5⟩ :=
    MeromorphicOn.windingNumber_image_eq_zeros_sub_poles hΩ hf hγ hsimple hpos hmem hreg
  have h1' : windingNumber η 0 = (((Z - P : ℤ)) : ℂ) := h1
  have h2' : (2 * π * I)⁻¹ * ∫ᶜ z in γ, logDeriv f z • ContinuousLinearMap.id ℂ ℂ =
      windingNumber η 0 := h2
  have h4' : (2 * π * I)⁻¹ * ∫ᶜ z in γ.symm, logDeriv f z • ContinuousLinearMap.id ℂ ℂ =
      -((2 * π * I)⁻¹ * ∫ᶜ z in γ, logDeriv f z • ContinuousLinearMap.id ℂ ℂ) := h4
  have h5' : windingNumber η.symm 0 = -windingNumber η 0 := h5
  refine ⟨?_, ?_⟩
  · rw [h5', h1']
    push_cast
    ring
  · rw [h4', h2', h1']

/-- A single simple zero inside the contour contributes winding number one; the logarithmic
integral detects it, and a continuous argument varies by `2 * π` along the image. -/
example {Ω : Set ℂ} (hΩ : IsOpen Ω) {x : ℂ} {γ : Path x x}
    (hγ : γ.IsPiecewiseC1) (hsimple : InjOn γ (Iio 1))
    (hpos : ∀ z ∈ (range γ).inside, windingNumber γ z = 1)
    (hmem : (range γ).inside ∪ range γ ⊆ Ω)
    {w₀ : ℂ} (hw₀ : w₀ ∈ (range γ).inside)
    (hη : ContinuousOn (fun z => z - w₀) (range γ)) :
    windingNumber (γ.map' (f := fun z => z - w₀) hη) 0 = 1 ∧
      (2 * π * I)⁻¹ * ∫ᶜ z in γ, logDeriv (fun z => z - w₀) z • ContinuousLinearMap.id ℂ ℂ = 1 ∧
      ∃ θ : C(unitInterval, ℝ), (∀ t, (γ.map' (f := fun z => z - w₀) hη) t =
          ‖(γ.map' (f := fun z => z - w₀) hη) t‖ • exp ((θ t : ℂ) * I)) ∧
        (((θ 1 - θ 0) / (2 * π) : ℝ) : ℂ) = 1 := by
  have hanΩ : AnalyticOnNhd ℂ (fun z => z - w₀) Ω := by fun_prop
  have hf : MeromorphicOn (fun z => z - w₀) Ω := hanΩ.meromorphicOn
  have hw₀' : w₀ ∉ range γ := (Set.mem_inside.mp hw₀).1
  have hreg : ∀ z ∈ range γ, AnalyticAt ℂ (fun z => z - w₀) z ∧ (fun z => z - w₀) z ≠ 0 := by
    intro z hz
    refine ⟨by fun_prop, ?_⟩
    change z - w₀ ≠ 0
    exact sub_ne_zero.mpr fun h => hw₀' (h ▸ hz)
  obtain ⟨h1, h2, h3, -, -⟩ :=
    MeromorphicOn.windingNumber_image_eq_zeros_sub_poles hΩ hf hγ hsimple hpos hmem hreg
  have hside : ∀ x : ℂ, x ≠ w₀ →
      (range γ).inside.indicator
        (fun z => (MeromorphicOn.divisor (fun z => z - w₀) Ω)⁺ z) x = 0 := by
    intro x hx
    by_cases hDx : x ∈ (range γ).inside
    · rw [Set.indicator_of_mem hDx _]
      change (((MeromorphicOn.divisor (fun z => z - w₀) Ω x))⁺) = 0
      rw [MeromorphicOn.divisor_sub_const_of_ne hx]
      decide
    · exact Set.indicator_of_notMem hDx _
  have hZ : (∑ᶠ z ∈ (range γ).inside,
      (MeromorphicOn.divisor (fun z => z - w₀) Ω)⁺ z) = 1 := by
    rw [finsum_mem_def, finsum_eq_single _ w₀ hside]
    rw [Set.indicator_of_mem hw₀ _]
    change (((MeromorphicOn.divisor (fun z => z - w₀) Ω w₀))⁺) = 1
    rw [MeromorphicOn.divisor_sub_const_self (hmem (Or.inl hw₀))]
    decide
  have hP : (∑ᶠ z ∈ (range γ).inside,
      (MeromorphicOn.divisor (fun z => z - w₀) Ω)⁻ z) = 0 := by
    rw [finsum_mem_congr rfl (fun z hz => by
      change (((MeromorphicOn.divisor (fun z => z - w₀) Ω z))⁻) = 0
      by_cases hzw : z = w₀
      · rw [hzw, MeromorphicOn.divisor_sub_const_self (hmem (Or.inl hw₀))]
        decide
      · rw [MeromorphicOn.divisor_sub_const_of_ne hzw]
        decide)]
    exact finsum_mem_zero _
  have h1' : windingNumber (γ.map' (f := fun z => z - w₀) hη) 0 =
      ((((∑ᶠ z ∈ (range γ).inside, (MeromorphicOn.divisor (fun z => z - w₀) Ω)⁺ z) -
        (∑ᶠ z ∈ (range γ).inside, (MeromorphicOn.divisor (fun z => z - w₀) Ω)⁻ z) : ℤ)) : ℂ) := h1
  have h2' : (2 * π * I)⁻¹ * ∫ᶜ z in γ, logDeriv (fun z => z - w₀) z •
      ContinuousLinearMap.id ℂ ℂ =
      windingNumber (γ.map' (f := fun z => z - w₀) hη) 0 := h2
  rw [hZ, hP] at h1'
  simp only [sub_zero, Int.cast_one] at h1'
  obtain ⟨θ, hθdef, hθvar⟩ := h3
  refine ⟨h1', ?_, θ, hθdef, hθvar.trans h1'⟩
  rw [h2', h1']

/-- A single simple pole inside the contour contributes winding number minus one; the logarithmic
integral detects it, and a continuous argument varies by `-2 * π` along the image. -/
example {Ω : Set ℂ} (hΩ : IsOpen Ω) {x : ℂ} {γ : Path x x}
    (hγ : γ.IsPiecewiseC1) (hsimple : InjOn γ (Iio 1))
    (hpos : ∀ z ∈ (range γ).inside, windingNumber γ z = 1)
    (hmem : (range γ).inside ∪ range γ ⊆ Ω)
    {w₀ : ℂ} (hw₀ : w₀ ∈ (range γ).inside)
    (hη : ContinuousOn (fun z => (z - w₀)⁻¹) (range γ)) :
    windingNumber (γ.map' (f := fun z => (z - w₀)⁻¹) hη) 0 = -1 ∧
      (2 * π * I)⁻¹ * ∫ᶜ z in γ, logDeriv (fun z => (z - w₀)⁻¹) z • ContinuousLinearMap.id ℂ ℂ
        = -1 ∧
      ∃ θ : C(unitInterval, ℝ), (∀ t, (γ.map' (f := fun z => (z - w₀)⁻¹) hη) t =
          ‖(γ.map' (f := fun z => (z - w₀)⁻¹) hη) t‖ • exp ((θ t : ℂ) * I)) ∧
        (((θ 1 - θ 0) / (2 * π) : ℝ) : ℂ) = -1 := by
  have hanΩ : AnalyticOnNhd ℂ (fun z => z - w₀) Ω := by fun_prop
  have hf : MeromorphicOn (fun z => (z - w₀)⁻¹) Ω := hanΩ.meromorphicOn.fun_inv
  have hw₀' : w₀ ∉ range γ := (Set.mem_inside.mp hw₀).1
  have hreg : ∀ z ∈ range γ, AnalyticAt ℂ (fun z => (z - w₀)⁻¹) z ∧
      (fun z => (z - w₀)⁻¹) z ≠ 0 := by
    intro z hz
    have hne : z - w₀ ≠ 0 := sub_ne_zero.mpr fun h => hw₀' (h ▸ hz)
    have han : AnalyticAt ℂ (fun z => z - w₀) z := by fun_prop
    refine ⟨han.fun_inv hne, ?_⟩
    change (z - w₀)⁻¹ ≠ 0
    exact inv_ne_zero hne
  obtain ⟨h1, h2, h3, -, -⟩ :=
    MeromorphicOn.windingNumber_image_eq_zeros_sub_poles hΩ hf hγ hsimple hpos hmem hreg
  have hdiv_self : MeromorphicOn.divisor (fun z => (z - w₀)⁻¹) Ω w₀ = -1 := by
    rw [MeromorphicOn.divisor_fun_inv]
    simp only [Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply,
      MeromorphicOn.divisor_sub_const_self (hmem (Or.inl hw₀))]
  have hdiv_ne : ∀ x : ℂ, x ≠ w₀ →
      MeromorphicOn.divisor (fun z => (z - w₀)⁻¹) Ω x = 0 := by
    intro x hx
    rw [MeromorphicOn.divisor_fun_inv]
    simp only [Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply,
      MeromorphicOn.divisor_sub_const_of_ne hx, neg_zero]
  have hside : ∀ x : ℂ, x ≠ w₀ →
      (range γ).inside.indicator
        (fun z => (MeromorphicOn.divisor (fun z => (z - w₀)⁻¹) Ω)⁻ z) x = 0 := by
    intro x hx
    by_cases hDx : x ∈ (range γ).inside
    · rw [Set.indicator_of_mem hDx _]
      change (((MeromorphicOn.divisor (fun z => (z - w₀)⁻¹) Ω x))⁻) = 0
      rw [hdiv_ne x hx]
      decide
    · exact Set.indicator_of_notMem hDx _
  have hP : (∑ᶠ z ∈ (range γ).inside,
      (MeromorphicOn.divisor (fun z => (z - w₀)⁻¹) Ω)⁻ z) = 1 := by
    rw [finsum_mem_def, finsum_eq_single _ w₀ hside]
    rw [Set.indicator_of_mem hw₀ _]
    change (((MeromorphicOn.divisor (fun z => (z - w₀)⁻¹) Ω w₀))⁻) = 1
    rw [hdiv_self]
    decide
  have hZ : (∑ᶠ z ∈ (range γ).inside,
      (MeromorphicOn.divisor (fun z => (z - w₀)⁻¹) Ω)⁺ z) = 0 := by
    rw [finsum_mem_congr rfl (fun z hz => by
      change (((MeromorphicOn.divisor (fun z => (z - w₀)⁻¹) Ω z))⁺) = 0
      by_cases hzw : z = w₀
      · rw [hzw, hdiv_self]
        decide
      · rw [hdiv_ne z hzw]
        decide)]
    exact finsum_mem_zero _
  have h1' : windingNumber (γ.map' (f := fun z => (z - w₀)⁻¹) hη) 0 =
      ((((∑ᶠ z ∈ (range γ).inside, (MeromorphicOn.divisor (fun z => (z - w₀)⁻¹) Ω)⁺ z) -
        (∑ᶠ z ∈ (range γ).inside, (MeromorphicOn.divisor (fun z => (z - w₀)⁻¹) Ω)⁻ z)
        : ℤ)) : ℂ) := h1
  have h2' : (2 * π * I)⁻¹ * ∫ᶜ z in γ, logDeriv (fun z => (z - w₀)⁻¹) z •
      ContinuousLinearMap.id ℂ ℂ =
      windingNumber (γ.map' (f := fun z => (z - w₀)⁻¹) hη) 0 := h2
  rw [hZ, hP] at h1'
  simp only [zero_sub, Int.cast_neg, Int.cast_one] at h1'
  obtain ⟨θ, hθdef, hθvar⟩ := h3
  refine ⟨h1', ?_, θ, hθdef, hθvar.trans h1'⟩
  rw [h2', h1']

end MathlibExtTest.Analysis.Complex.VariationOfArgument
