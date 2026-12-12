/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SiegelSymplecticAction
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Lower bounds for the diagonal of `Im τ` on Siegel's fundamental domain

For `τ` in Siegel's fundamental domain `𝔉_g` (conditions S. 1–S. 3 of F. Pazuki, *Theta height
and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49, §2.1), every diagonal entry of
`Y = Im τ` satisfies `Y_{i,i} ≥ √3 / 2`; in particular `Im(τ_{1,1}) ≥ √3 / 2` in one-based
indices. S. David states this in *Fonctions thêta et points de torsion des variétés abéliennes*,
Compositio Math. 78 (1991), 121–160, §6 (Appendice), p. 157: "De plus, `∀ τ ∈ 𝔉_g` on a
`y₁ ≥ √3/2`", with `y_k = y_{k,k}` the diagonal entries of `y = Im τ`.

The proof is the classical one. For `γ ∈ Sp_{2g}(ℤ)` and `M = λ τ + μ`,
`Im(γ · τ) = (M⁻¹)^* (Im τ) M⁻¹` gives `det Im(γ · τ) = det(Im τ) / |det M|²`, so condition S. 1
says `|det(λ τ + μ)| ≥ 1` for every `γ ∈ Sp_{2g}(ℤ)`. For the element `S_i` of `Sp_{2g}(ℤ)` that
acts as `(0 -1; 1 0)` on the `i`-th coordinate and as the identity on the others,
`det(λ τ + μ) = τ_{i,i}`, so `|τ_{i,i}| ≥ 1`. Condition S. 2 gives `|Re τ_{i,i}| ≤ 1/2`, hence
`(Im τ_{i,i})² ≥ 1 - 1/4 = 3/4`, and `Im τ_{i,i} > 0` as `Im τ` is positive definite.

Indices are zero-based: `Fin g = {0, …, g - 1}`.

## Main definitions

* `Siegel.coordinateS i`: the element `S_i` of `Sp_{2g}(ℤ)`, with blocks
  `α = μ = 1 - E_{i,i}`, `β = -E_{i,i}`, `λ = E_{i,i}`.

## Main results

* `Siegel.det_map_im_smul`: `det Im(γ · τ) = det(Im τ) / |det(λ τ + μ)|²`.
* `Siegel.one_le_normSq_det_smul_denom_of_siegelS1`: under S. 1, `|det(λ τ + μ)|² ≥ 1` for every
  `γ ∈ Sp_{2g}(ℤ)`.
* `Siegel.one_le_normSq_of_siegelS1`: under S. 1, `|τ_{i,i}|² ≥ 1` for every `i`.
* `Siegel.sqrt_three_div_two_le_im_of_mem_fundamentalDomain`: `Im τ_{i,i} ≥ √3 / 2` for every
  `τ ∈ 𝔉_g` and every `i`; `Siegel.sqrt_three_div_two_le_im_zero_zero` is the case `i = 0`.
* `Siegel.sqrt_three_div_two_le_im_zero_zero_and_monotone_im_diag`: for `τ ∈ 𝔉_g`,
  `Im τ_{0,0} ≥ √3 / 2`, the diagonal `k ↦ Im τ_{k,k}` is monotone (condition S. 3), and
  `Im τ_{k,k} ≥ √3 / 2` for every `k`, in one statement.
-/

@[expose] public section

open Matrix

namespace Siegel

variable {g : ℕ}

/-- The element `S_i` of `Sp_{2g}(ℤ)` that acts as `(0 -1; 1 0)` on the `i`-th coordinate and as
the identity on the others: its blocks are `α = μ = 1 - E_{i,i}`, `β = -E_{i,i}` and
`λ = E_{i,i}`, with `E_{i,i}` the matrix unit, written as diagonal matrices. Membership in
`Sp_{2g}(ℤ)` is `Siegel.coordinateS_mem_Sp`. -/
def coordinateS (i : Fin g) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks (diagonal (1 - Pi.single i 1)) (-diagonal (Pi.single i 1))
    (diagonal (Pi.single i 1)) (diagonal (1 - Pi.single i 1))

/-- **`S_i ∈ Sp_{2g}(ℤ)`**: the matrix `Siegel.coordinateS i` satisfies `ᵗS_i J S_i = J`. -/
theorem coordinateS_mem_Sp (i : Fin g) : coordinateS i ∈ Sp g := by
  rw [mem_Sp_iff, coordinateS, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  congr 1 <;> refine Matrix.ext fun a b => ?_ <;>
    simp [diagonal_apply, Pi.single_apply] <;> split_ifs <;> simp_all [Matrix.one_apply]

/-- **`det(λ τ + μ) = τ_{i,i}` for `γ = S_i`**: the matrix `λ τ + μ` of `Siegel.coordinateS i`
has `i`-th row `(τ_{i,0}, …, τ_{i,g-1})` and agrees with the identity matrix in its other rows, so
its determinant is `τ_{i,i}`, for every `g × g` complex matrix `τ`. -/
theorem det_coordinateS_denom (i : Fin g) (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((coordinateS i).toBlocks₂₁.map (Int.cast : ℤ → ℂ) * τ +
      (coordinateS i).toBlocks₂₂.map (Int.cast : ℤ → ℂ)).det = τ i i := by
  have h : (coordinateS i).toBlocks₂₁.map (Int.cast : ℤ → ℂ) * τ +
      (coordinateS i).toBlocks₂₂.map (Int.cast : ℤ → ℂ) =
      1 + replicateCol Unit (Pi.single i (1 : ℂ)) * replicateRow Unit (τ i - Pi.single i 1) := by
    refine Matrix.ext fun a b => ?_
    simp [coordinateS, Matrix.mul_apply, diagonal_apply, Pi.single_apply, Matrix.one_apply,
      replicateCol, replicateRow]
    split_ifs <;> simp_all
  rw [h, det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, Pi.single_apply]

private theorem det_map_ofReal (A : Matrix (Fin g) (Fin g) ℝ) :
    (A.map ((↑) : ℝ → ℂ)).det = (A.det : ℂ) :=
  (RingHom.map_det Complex.ofRealHom A).symm

/-- **The determinant of `Im(γ · τ)`**: for `γ = (α β; λ μ) ∈ Sp_{2g}(ℤ)` and `τ ∈ 𝔖_g`,
`det Im(γ · τ) = det(Im τ) / |det(λ τ + μ)|²`. -/
theorem det_map_im_smul {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ Sp g)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g) :
    ((smul γ τ).map Complex.im).det = (τ.map Complex.im).det /
      Complex.normSq (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * τ +
        γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)).det := by
  have hM := isUnit_det_smul_denom hγ hτ
  have h := congrArg Matrix.det (map_im_smul hγ hτ)
  set M := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * τ + γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)
  have hd : M.det ≠ 0 := hM.ne_zero
  have hdc : (starRingEnd ℂ) M.det ≠ 0 := (map_ne_zero _).mpr hd
  rw [det_mul, det_mul, det_conjTranspose, det_nonsing_inv, Ring.inverse_eq_inv',
    det_map_ofReal, det_map_ofReal] at h
  apply Complex.ofReal_injective
  rw [h, Complex.ofReal_div, Complex.normSq_eq_conj_mul_self, Complex.star_def, map_inv₀]
  field_simp

/-- **Condition S. 1 bounds `|det(λ τ + μ)|` below**: if `τ ∈ 𝔖_g` satisfies condition S. 1 of
Siegel's fundamental domain, then `|det(λ τ + μ)|² ≥ 1` for every
`γ = (α β; λ μ) ∈ Sp_{2g}(ℤ)`. -/
theorem one_le_normSq_det_smul_denom_of_siegelS1 {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) (h1 : SiegelS1 τ)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ Sp g) :
    1 ≤ Complex.normSq (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * τ +
        γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)).det := by
  have hN := Complex.normSq_pos.mpr (isUnit_det_smul_denom hγ hτ).ne_zero
  have hY := hτ.2.det_pos
  have h := h1 γ hγ
  rw [det_map_im_smul hγ hτ, div_le_iff₀ hN] at h
  nlinarith

/-- **Condition S. 1 bounds the diagonal entries below**: if `τ ∈ 𝔖_g` satisfies condition S. 1
of Siegel's fundamental domain, then `|τ_{i,i}|² ≥ 1` for every `i`. -/
theorem one_le_normSq_of_siegelS1 {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) (h1 : SiegelS1 τ) (i : Fin g) : 1 ≤ Complex.normSq (τ i i) := by
  simpa [det_coordinateS_denom] using
    one_le_normSq_det_smul_denom_of_siegelS1 hτ h1 (coordinateS_mem_Sp i)

/-- **Lower bound for the diagonal of `Im τ` on Siegel's fundamental domain**: for every
`τ ∈ 𝔉_g` and every `i`, `Im(τ_{i,i}) ≥ √3 / 2`. Only conditions S. 1 and S. 2 are used.

Source: S. David, *Fonctions thêta et points de torsion des variétés abéliennes*, Compositio
Math. 78 (1991), 121–160, §6, p. 157 ("`∀ τ ∈ 𝔉_g` on a `y₁ ≥ √3/2`", for the first diagonal
entry `y₁` of `Im τ`); David cites J.-I. Igusa, *Theta functions*, Springer, 1972, Chapter V, §4,
for the conditions S. 1–S. 3. -/
theorem sqrt_three_div_two_le_im_of_mem_fundamentalDomain {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ fundamentalDomain g) (i : Fin g) : √3 / 2 ≤ (τ i i).im := by
  obtain ⟨hτ, h1, h2, -⟩ := hτ
  have hn := one_le_normSq_of_siegelS1 hτ h1 i
  have hre := h2 i i
  have him : 0 < (τ i i).im := by simpa using hτ.2.diag_pos (i := i)
  rw [Complex.normSq_apply] at hn
  rw [abs_le] at hre
  rw [div_le_iff₀ two_pos, Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith

/-- **Lower bound for the first diagonal entry**: for `g ≥ 1` and `τ ∈ 𝔉_g`,
`Im(τ_{0,0}) ≥ √3 / 2` (zero-based indices; `Im(τ_{1,1}) ≥ √3 / 2` in one-based ones).

Source: S. David, *Fonctions thêta et points de torsion des variétés abéliennes*, Compositio
Math. 78 (1991), 121–160, §6, p. 157. -/
theorem sqrt_three_div_two_le_im_zero_zero [NeZero g] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ fundamentalDomain g) : √3 / 2 ≤ (τ 0 0).im :=
  sqrt_three_div_two_le_im_of_mem_fundamentalDomain hτ 0

/-- **Lower bound for the first diagonal entry on Siegel's fundamental domain.** Let `g ≥ 1` and
let `τ = X + iY` lie in Siegel's fundamental domain `𝔉_g`, with `Y = (y_{ij})`. Then
`y_{11} ≥ √3 / 2`, and `y_{11} ≤ y_{22} ≤ ⋯ ≤ y_{gg}`, so `y_{kk} ≥ √3 / 2` for every `k`. Indices
are zero-based here: `y_{11}` is `Im(τ_{0,0})`, and the diagonal `k ↦ Im(τ_{k,k})` is monotone on
`Fin g`. The monotonicity is condition S. 3 for the standard basis vector `ξ = e_l`, for which
`gcd(ξ_k, …, ξ_{g-1}) = 1` whenever `k ≤ l`.

Source: S. David, *Fonctions thêta et points de torsion des variétés abéliennes*, Compositio
Math. 78 (1991), 121–160, §6, p. 157 ("si `y` vérifie (S.3), on a : `0 < y₁ ≤ ⋯ ≤ y_g`", and
"`∀ τ ∈ 𝔉_g` on a `y₁ ≥ √3/2`"); David cites J.-I. Igusa, *Theta functions*, Springer, 1972,
Chapter V, §4, for the conditions S. 1–S. 3. -/
theorem sqrt_three_div_two_le_im_zero_zero_and_monotone_im_diag [NeZero g]
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ fundamentalDomain g) :
    √3 / 2 ≤ (τ 0 0).im ∧ Monotone (fun k : Fin g ↦ (τ k k).im) ∧
      ∀ k : Fin g, √3 / 2 ≤ (τ k k).im := by
  refine ⟨sqrt_three_div_two_le_im_zero_zero hτ, fun k l hkl ↦ ?_,
    sqrt_three_div_two_le_im_of_mem_fundamentalDomain hτ⟩
  classical
  have hgcd : (Finset.univ.filter (k ≤ ·)).gcd (Pi.single l (1 : ℤ)) = 1 := by
    rw [← Finset.normalize_gcd, normalize_eq_one]
    refine isUnit_of_dvd_one ?_
    simpa using Finset.gcd_dvd (f := Pi.single l (1 : ℤ)) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ l, hkl⟩)
  have h := hτ.2.2.2.1 k (Pi.single l 1) hgcd
  simpa [Pi.single_apply] using h

end Siegel
