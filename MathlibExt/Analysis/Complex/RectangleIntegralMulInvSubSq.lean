/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.RectilinearCycle
public import MathlibExt.Analysis.Complex.SecondOrderDivDiff

/-!
# The rectangle integral of `ψ(s) / (s - c)²`

For `ψ` holomorphic on an open set containing a closed axis-parallel rectangle `R` and `c` in the
interior of `R`, the boundary integral of `s ↦ ψ(s) (s - c)^{-2}` over `R` is `2πi ψ'(c)`
(`RectilinearRectangle.boundaryIntegral_ofBounds_mul_inv_sub_sq`). The proof writes
`ψ(s) (s - c)^{-2} = ψ(c) (s - c)^{-2} + ψ'(c) (s - c)^{-1} + k(s)` off `c`, with `k` the
second-order divided difference: the first term integrates to `0` side by side against the
antiderivative `-(s - c)^{-1}`, the second to `2πi`, and the third to `0` by Cauchy–Goursat.
-/

@[expose] public section

open Complex Set intervalIntegral
open scoped Interval

namespace RectilinearRectangle

-- The four sides of `R(x₀, x₁, y₀, y₁)` lie in its carrier and avoid an interior point `c`.
private lemma side_mem {x₀ x₁ y₀ y₁ : ℝ} {c : ℂ} (h0 : x₀ < c.re) (h1 : c.re < x₁)
    (h2 : y₀ < c.im) (h3 : c.im < y₁) :
    (∀ x ∈ [[x₀, x₁]], ((x : ℂ) + y₀ * I) ∈ (ofBounds x₀ x₁ y₀ y₁).carrier \ {c}) ∧
    (∀ x ∈ [[x₀, x₁]], ((x : ℂ) + y₁ * I) ∈ (ofBounds x₀ x₁ y₀ y₁).carrier \ {c}) ∧
    (∀ y ∈ [[y₀, y₁]], ((x₁ : ℂ) + y * I) ∈ (ofBounds x₀ x₁ y₀ y₁).carrier \ {c}) ∧
    (∀ y ∈ [[y₀, y₁]], ((x₀ : ℂ) + y * I) ∈ (ofBounds x₀ x₁ y₀ y₁).carrier \ {c}) := by
  have mem : ∀ x y : ℝ, x ∈ [[x₀, x₁]] → y ∈ [[y₀, y₁]] →
      ((x : ℂ) + y * I) ∈ (ofBounds x₀ x₁ y₀ y₁).carrier := by
    intro x y hx hy
    rw [carrier, Complex.Rectangle, Complex.mem_reProdIm]
    simpa using (show x ∈ [[x₀, x₁]] ∧ y ∈ [[y₀, y₁]] from ⟨hx, hy⟩)
  refine ⟨fun x hx => ⟨mem x y₀ hx left_mem_uIcc, ?_⟩,
    fun x hx => ⟨mem x y₁ hx right_mem_uIcc, ?_⟩,
    fun y hy => ⟨mem x₁ y right_mem_uIcc hy, ?_⟩, fun y hy => ⟨mem x₀ y left_mem_uIcc hy, ?_⟩⟩ <;>
  · intro h
    have him := congrArg Complex.im (Set.mem_singleton_iff.1 h)
    have hre := congrArg Complex.re (Set.mem_singleton_iff.1 h)
    simp at him hre
    linarith

-- Boundary integrals depend only on the values on the four sides.
private lemma boundaryIntegral_congr_sides {x₀ x₁ y₀ y₁ : ℝ} {S : Set ℂ} {f g : ℂ → ℂ}
    (hfg : EqOn f g S)
    (hS : (∀ x ∈ [[x₀, x₁]], ((x : ℂ) + y₀ * I) ∈ S) ∧ (∀ x ∈ [[x₀, x₁]], ((x : ℂ) + y₁ * I) ∈ S) ∧
      (∀ y ∈ [[y₀, y₁]], ((x₁ : ℂ) + y * I) ∈ S) ∧ (∀ y ∈ [[y₀, y₁]], ((x₀ : ℂ) + y * I) ∈ S)) :
    (ofBounds x₀ x₁ y₀ y₁).boundaryIntegral f = (ofBounds x₀ x₁ y₀ y₁).boundaryIntegral g := by
  obtain ⟨hb, ht, hr, hl⟩ := hS
  simp only [boundaryIntegral, ofBounds_first_re, ofBounds_first_im, ofBounds_second_re,
    ofBounds_second_im]
  rw [integral_congr (fun x hx => hfg (hb x hx)), integral_congr (fun x hx => hfg (ht x hx)),
    integral_congr (fun y hy => hfg (hr y hy)), integral_congr (fun y hy => hfg (hl y hy))]

-- Additivity of boundary integrals for functions continuous on a set containing the sides.
private lemma boundaryIntegral_add {x₀ x₁ y₀ y₁ : ℝ} {S : Set ℂ} {f g : ℂ → ℂ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hS : (∀ x ∈ [[x₀, x₁]], ((x : ℂ) + y₀ * I) ∈ S) ∧ (∀ x ∈ [[x₀, x₁]], ((x : ℂ) + y₁ * I) ∈ S) ∧
      (∀ y ∈ [[y₀, y₁]], ((x₁ : ℂ) + y * I) ∈ S) ∧ (∀ y ∈ [[y₀, y₁]], ((x₀ : ℂ) + y * I) ∈ S)) :
    (ofBounds x₀ x₁ y₀ y₁).boundaryIntegral (fun z => f z + g z) =
      (ofBounds x₀ x₁ y₀ y₁).boundaryIntegral f + (ofBounds x₀ x₁ y₀ y₁).boundaryIntegral g := by
  obtain ⟨hb, ht, hr, hl⟩ := hS
  have hor : ∀ y : ℝ, (∀ x ∈ [[x₀, x₁]], ((x : ℂ) + y * I) ∈ S) → ∀ h : ℂ → ℂ,
      ContinuousOn h S → IntervalIntegrable (fun x : ℝ => h ((x : ℂ) + y * I)) MeasureTheory.volume
        x₀ x₁ := fun y hy h hh =>
    (hh.comp (by fun_prop) (fun x hx => hy x hx)).intervalIntegrable
  have ver : ∀ x : ℝ, (∀ y ∈ [[y₀, y₁]], ((x : ℂ) + y * I) ∈ S) → ∀ h : ℂ → ℂ,
      ContinuousOn h S → IntervalIntegrable (fun y : ℝ => h ((x : ℂ) + y * I)) MeasureTheory.volume
        y₀ y₁ := fun x hx h hh =>
    (hh.comp (by fun_prop) (fun y hy => hx y hy)).intervalIntegrable
  simp only [boundaryIntegral, ofBounds_first_re, ofBounds_first_im, ofBounds_second_re,
    ofBounds_second_im]
  rw [integral_add (hor y₀ hb f hf) (hor y₀ hb g hg),
    integral_add (hor y₁ ht f hf) (hor y₁ ht g hg),
    integral_add (ver x₁ hr f hf) (ver x₁ hr g hg), integral_add (ver x₀ hl f hf) (ver x₀ hl g hg)]
  simp only [smul_add]
  abel

private lemma boundaryIntegral_const_mul (r : RectilinearRectangle) (a : ℂ) (f : ℂ → ℂ) :
    r.boundaryIntegral (fun z => a * f z) = a * r.boundaryIntegral f := by
  simp only [boundaryIntegral, integral_const_mul, smul_eq_mul]
  ring

-- The boundary integral of `(s - c)^{-2}` vanishes, by the fundamental theorem of calculus on
-- each side with the antiderivative `-(s - c)^{-1}`.
private lemma boundaryIntegral_inv_sub_sq {x₀ x₁ y₀ y₁ : ℝ} {c : ℂ}
    (hS : (∀ x ∈ [[x₀, x₁]], ((x : ℂ) + y₀ * I) ≠ c) ∧ (∀ x ∈ [[x₀, x₁]], ((x : ℂ) + y₁ * I) ≠ c) ∧
      (∀ y ∈ [[y₀, y₁]], ((x₁ : ℂ) + y * I) ≠ c) ∧ (∀ y ∈ [[y₀, y₁]], ((x₀ : ℂ) + y * I) ≠ c)) :
    (ofBounds x₀ x₁ y₀ y₁).boundaryIntegral (fun z => ((z - c) ^ 2)⁻¹) = 0 := by
  obtain ⟨hb, ht, hr, hl⟩ := hS
  have hF : ∀ z : ℂ, z ≠ c → HasDerivAt (fun w : ℂ => -(w - c)⁻¹) ((z - c) ^ 2)⁻¹ z := by
    intro z hz
    have h := (((hasDerivAt_id' z).sub_const c).inv (sub_ne_zero.2 hz)).neg
    rw [show -(-1 / (z - c) ^ 2) = ((z - c) ^ 2)⁻¹ by rw [neg_div, neg_neg, one_div] ] at h
    exact h
  have hcont : ContinuousOn (fun z : ℂ => ((z - c) ^ 2)⁻¹) {c}ᶜ :=
    ((continuous_id.sub continuous_const).pow 2).continuousOn.inv₀ fun z hz =>
      pow_ne_zero 2 (sub_ne_zero.2 hz)
  have hor : ∀ y : ℝ, (∀ x ∈ [[x₀, x₁]], ((x : ℂ) + y * I) ≠ c) →
      (∫ x : ℝ in x₀..x₁, (((x : ℂ) + y * I - c) ^ 2)⁻¹) =
        -(((x₁ : ℂ) + y * I) - c)⁻¹ - -(((x₀ : ℂ) + y * I) - c)⁻¹ := by
    intro y hy
    apply integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => -(((x : ℂ) + y * I) - c)⁻¹)
    · intro x hx
      exact ((hF _ (hy x hx)).comp_add_const (x : ℂ) (y * I)).comp_ofReal
    · exact (hcont.comp (by fun_prop) (fun x hx => hy x hx)).intervalIntegrable
  have ver : ∀ x : ℝ, (∀ y ∈ [[y₀, y₁]], ((x : ℂ) + y * I) ≠ c) →
      I • (∫ y : ℝ in y₀..y₁, (((x : ℂ) + y * I - c) ^ 2)⁻¹) =
        -(((x : ℂ) + y₁ * I) - c)⁻¹ - -(((x : ℂ) + y₀ * I) - c)⁻¹ := by
    intro x hx
    rw [smul_eq_mul, ← integral_const_mul]
    apply integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => -(((x : ℂ) + y * I) - c)⁻¹)
      (f' := fun y : ℝ => I * (((x : ℂ) + y * I - c) ^ 2)⁻¹)
    · intro y hy
      have hlin : HasDerivAt (fun w : ℂ => (x : ℂ) + w * I) I (y : ℂ) := by
        simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (x : ℂ)
      refine (((hF _ (hx y hy)).comp (y : ℂ) hlin).comp_ofReal).congr_deriv ?_
      ring
    · exact (continuous_const.continuousOn.mul
        (hcont.comp (by fun_prop) (fun y hy => hx y hy))).intervalIntegrable
  simp only [boundaryIntegral, ofBounds_first_re, ofBounds_first_im, ofBounds_second_re,
    ofBounds_second_im]
  rw [hor y₀ hb, hor y₁ ht, ver x₁ hr, ver x₀ hl]
  ring

/-- **The rectangle integral of `ψ(s) / (s - c)²`.** Let `x₀, x₁, y₀, y₁` be real numbers and `c`
a complex number with `x₀ < Re c < x₁` and `y₀ < Im c < y₁`, let `Ω` be an open set containing the
closed rectangle `R` with corners `x₀ + iy₀` and `x₁ + iy₁`, and let `ψ` be holomorphic on `Ω`.
Then the boundary integral of `s ↦ ψ(s) (s - c)^{-2}` over `R` is `2πi ψ'(c)`.

The proof writes `ψ(s) (s - c)^{-2} = ψ(c) (s - c)^{-2} + ψ'(c) (s - c)^{-1} + k(s)` on the
boundary, with `k` the second-order divided difference of `ψ` at `c`, holomorphic on `Ω`; the term
`(s - c)^{-2}` integrates to `0` on the boundary against the antiderivative `-(s - c)^{-1}` side by
side, the term `(s - c)^{-1}` to `2πi`, and `k` to `0` by the Cauchy–Goursat theorem.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.2, p. 315 (the residue of the double pole at
`s = 1` in the evaluation of `J(U)`). -/
theorem boundaryIntegral_ofBounds_mul_inv_sub_sq {x₀ x₁ y₀ y₁ : ℝ} {c : ℂ}
    (h0 : x₀ < c.re) (h1 : c.re < x₁) (h2 : y₀ < c.im) (h3 : c.im < y₁) {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hR : (ofBounds x₀ x₁ y₀ y₁).carrier ⊆ Ω) {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ Ω) :
    (ofBounds x₀ x₁ y₀ y₁).boundaryIntegral (fun s => ψ s * ((s - c) ^ 2)⁻¹) =
      2 * Real.pi * I * deriv ψ c := by
  have hcR : c ∈ (ofBounds x₀ x₁ y₀ y₁).carrier := by
    rw [carrier, Complex.Rectangle, Complex.mem_reProdIm]
    simp only [ofBounds_first_re, ofBounds_first_im, ofBounds_second_re, ofBounds_second_im,
      uIcc_of_le (h0.le.trans h1.le), uIcc_of_le (h2.le.trans h3.le), mem_Icc]
    exact ⟨⟨h0.le, h1.le⟩, h2.le, h3.le⟩
  obtain ⟨hk, hkval, -⟩ := MetaMathlibExt.differentiableOn_dslope_dslope hΩ (hR hcR) hψ
  set k := dslope (dslope ψ c) c
  set S := (ofBounds x₀ x₁ y₀ y₁).carrier \ {c}
  have hsides := side_mem h0 h1 h2 h3
  have hS : (∀ x ∈ [[x₀, x₁]], ((x : ℂ) + y₀ * I) ∈ S) ∧
      (∀ x ∈ [[x₀, x₁]], ((x : ℂ) + y₁ * I) ∈ S) ∧
      (∀ y ∈ [[y₀, y₁]], ((x₁ : ℂ) + y * I) ∈ S) ∧ (∀ y ∈ [[y₀, y₁]], ((x₀ : ℂ) + y * I) ∈ S) :=
    hsides
  have hne : ∀ z ∈ S, z - c ≠ 0 := fun z hz => sub_ne_zero.2 hz.2
  have hdecomp : EqOn (fun s => ψ s * ((s - c) ^ 2)⁻¹)
      (fun s => (ψ c * ((s - c) ^ 2)⁻¹ + deriv ψ c * (s - c)⁻¹) + k s) S := by
    intro s hs
    have h := hne s hs
    simp only [hkval s hs.2]
    field_simp
    ring
  have hψc : ContinuousOn ψ S := hψ.continuousOn.mono (fun z hz => hR hz.1)
  have hkc : ContinuousOn k S := hk.continuousOn.mono (fun z hz => hR hz.1)
  have hsq : ContinuousOn (fun s : ℂ => ((s - c) ^ 2)⁻¹) S :=
    ((continuous_id.sub continuous_const).pow 2).continuousOn.inv₀ fun z hz =>
      pow_ne_zero 2 (hne z hz)
  have hinv : ContinuousOn (fun s : ℂ => (s - c)⁻¹) S :=
    (continuous_id.sub continuous_const).continuousOn.inv₀ hne
  have hA : ContinuousOn (fun s : ℂ => ψ c * ((s - c) ^ 2)⁻¹) S := continuousOn_const.mul hsq
  have hB : ContinuousOn (fun s : ℂ => deriv ψ c * (s - c)⁻¹) S := continuousOn_const.mul hinv
  have e1 := boundaryIntegral_add (x₀ := x₀) (x₁ := x₁) (y₀ := y₀) (y₁ := y₁)
    (f := fun s => ψ c * ((s - c) ^ 2)⁻¹ + deriv ψ c * (s - c)⁻¹) (hA.add hB) hkc hS
  have e2 := boundaryIntegral_add (x₀ := x₀) (x₁ := x₁) (y₀ := y₀) (y₁ := y₁) hA hB hS
  beta_reduce at e1 e2
  rw [boundaryIntegral_congr_sides hdecomp hS, e1, e2, boundaryIntegral_const_mul,
    boundaryIntegral_const_mul,
    boundaryIntegral_ofBounds_inv_sub_eq_two_pi_mul_I h0 h1 h2 h3,
    boundaryIntegral_eq_zero _ (hk.mono hR),
    boundaryIntegral_inv_sub_sq ⟨fun x hx => (hsides.1 x hx).2, fun x hx => (hsides.2.1 x hx).2,
      fun y hy => (hsides.2.2.1 y hy).2, fun y hy => (hsides.2.2.2 y hy).2⟩]
  ring

end RectilinearRectangle
