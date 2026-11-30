/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SiegelRiemannForm
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The injectivity diameter of a period matrix

For a complex `g × g` matrix `τ = X + iY` (`X = Re τ`, `Y = Im τ` entrywise), the lattice
`Λ_τ = ℤ^g + τ ℤ^g ⊂ ℂ^g` and the Riemann form `H_τ(z, w) = ᵗz Y⁻¹ w̄` (`Siegel.riemannForm`),
`Siegel.injectivityDiameter τ` is

`ρ(τ) = inf_{(m, n) ∈ ℤ^g × ℤ^g, (m, n) ≠ (0, 0)} √(Re H_τ(τ n + m, τ n + m))`,

the infimum over the nonzero lattice vectors `γ = m + τ n` of `√H_τ(γ, γ)`. For `τ` in the Siegel
upper half space, `H_τ(γ, γ)` is a positive real number (`Siegel.riemannForm_pos`), and
`Siegel.injectivityDiameter_eq_iInf_sqrt_quadForm` writes it in coordinates:

`Re H_τ(m + τ n, m + τ n) = ᵗ(m + X n) Y⁻¹ (m + X n) + ᵗn Y n`,

so that `ρ(τ)` is the infimum of `√N(m, n)` over the nonzero pairs, for Autissier's
`N(m, n) = ᵗ(m + X n) Y⁻¹ (m + X n) + ᵗn Y n`.

## Proof

Write `γ = m + τ n = a + i b` with `a = m + X n` and `b = Y n` real. As `Y⁻¹` is real,
`Re(ᵗγ Y⁻¹ γ̄) = ᵗa Y⁻¹ a + ᵗb Y⁻¹ b`, and `ᵗ(Y n) Y⁻¹ (Y n) = ᵗ(Y n) n = ᵗn Y n` since `Y` is
invertible.
-/

open Complex Matrix

namespace Siegel

variable {g : ℕ}

-- The injectivity diameter `ρ(τ) = inf √(Re H_τ(γ, γ))` of `τ`, the infimum over the nonzero
-- lattice vectors `γ = τ n + m` of `Λ_τ = ℤ^g + τ ℤ^g`, indexed by the nonzero pairs `(m, n)`.
-- The lattice vector is written `τ n + m` as in `Siegel.im_riemannForm_lattice`.
@[expose] public noncomputable def injectivityDiameter (τ : Matrix (Fin g) (Fin g) ℂ) : ℝ :=
  ⨅ mn : {mn : (Fin g → ℤ) × (Fin g → ℤ) // mn ≠ 0},
    √((riemannForm τ ((τ *ᵥ fun k ↦ (mn.1.2 k : ℂ)) + fun k ↦ (mn.1.1 k : ℂ))
      ((τ *ᵥ fun k ↦ (mn.1.2 k : ℂ)) + fun k ↦ (mn.1.1 k : ℂ))).re)

/- For a real matrix `M` and `z = a + i b ∈ ℂ^g`, `Re(ᵗz M z̄) = ᵗa M a + ᵗb M b`. -/
private lemma re_dotProduct_mulVec_star (M : Matrix (Fin g) (Fin g) ℝ) (z : Fin g → ℂ) :
    (z ⬝ᵥ (M.map Complex.ofReal) *ᵥ star z).re =
      (fun i ↦ (z i).re) ⬝ᵥ M *ᵥ (fun i ↦ (z i).re) +
        (fun i ↦ (z i).im) ⬝ᵥ M *ᵥ (fun i ↦ (z i).im) := by
  simp only [dotProduct, mulVec, Complex.re_sum, Complex.mul_re, Complex.mul_im,
    map_apply, Complex.ofReal_re, Complex.ofReal_im, Pi.star_apply, Complex.star_def,
    Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, mul_neg, add_zero, neg_zero,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/- The real part of the lattice vector `τ n + m` is `m + X n`. -/
private lemma re_lattice (τ : Matrix (Fin g) (Fin g) ℂ) (m n : Fin g → ℤ) :
    (fun i ↦ (((τ *ᵥ fun k ↦ (n k : ℂ)) + fun k ↦ (m k : ℂ)) i).re) =
      (Int.cast ∘ m : Fin g → ℝ) + (τ.map re) *ᵥ (Int.cast ∘ n) := by
  ext i
  simp [mulVec, dotProduct, Complex.re_sum, add_comm]

/- The imaginary part of the lattice vector `τ n + m` is `Y n`. -/
private lemma im_lattice (τ : Matrix (Fin g) (Fin g) ℂ) (m n : Fin g → ℤ) :
    (fun i ↦ (((τ *ᵥ fun k ↦ (n k : ℂ)) + fun k ↦ (m k : ℂ)) i).im) =
      (τ.map im) *ᵥ (Int.cast ∘ n) := by
  ext i
  simp [mulVec, dotProduct, Complex.im_sum]

/-- **The injectivity diameter in coordinates.** Let `τ = X + iY` be a point of the Siegel upper
half space (`Siegel.upperHalfSpace`), with `X = Re τ` and `Y = Im τ`. The injectivity diameter
`ρ(τ)` (`Siegel.injectivityDiameter`), the infimum over the nonzero pairs
`(m, n) ∈ ℤ^g × ℤ^g` of `√(Re H_τ(τ n + m, τ n + m))` for the Riemann form
`H_τ(z, w) = ᵗz Y⁻¹ w̄` (`Siegel.riemannForm`), is

$$\rho(\tau) = \inf_{(m, n) \neq (0, 0)}
\sqrt{{}^t(m + X n)\, Y^{-1} (m + X n) + {}^t n\, Y n}.$$

In Lean the pairs run over `{mn : (Fin g → ℤ) × (Fin g → ℤ) // mn ≠ 0}`, with `m = mn.1.1` and
`n = mn.1.2`, and the infimum is `iInf` in `ℝ`.

**Background.** Autissier calls the first minimum of the lattice of periods of a principally
polarized complex abelian variety `(A; L)` its injectivity diameter (p. 1), and defines it as
`ρ(A; L)`, the minimum of `√H_L(γ, γ)` over the nonzero periods `γ` (§3.1, p. 4). For
`A(ℂ) ≃ ℂ^g / (ℤ^g + τ ℤ^g)` he writes `H_L(γ, γ) = ᵗγ̄ Y⁻¹ γ` at `γ = m + τ n` and expands it as
`ᵗ(m + X n) Y⁻¹ (m + X n) + ᵗn Y n` (proof of Lemme 3.2, p. 6). The value `ᵗγ Y⁻¹ γ̄` of
`Siegel.riemannForm` at `(γ, γ)` is the conjugate of `ᵗγ̄ Y⁻¹ γ`, with the same real part.

Source: P. Autissier, *Un lemme matriciel effectif*, read in arXiv:1104.5644v1: the injectivity
diameter, p. 1; §3.1, Définition, p. 4; the proof of Lemme 3.2, p. 6. -/
public theorem injectivityDiameter_eq_iInf_sqrt_quadForm {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) :
    injectivityDiameter τ = ⨅ mn : {mn : (Fin g → ℤ) × (Fin g → ℤ) // mn ≠ 0},
      √(((Int.cast ∘ mn.1.1 : Fin g → ℝ) + (τ.map re) *ᵥ (Int.cast ∘ mn.1.2)) ⬝ᵥ
          (τ.map im)⁻¹ *ᵥ ((Int.cast ∘ mn.1.1 : Fin g → ℝ) + (τ.map re) *ᵥ (Int.cast ∘ mn.1.2)) +
        (Int.cast ∘ mn.1.2 : Fin g → ℝ) ⬝ᵥ (τ.map im) *ᵥ (Int.cast ∘ mn.1.2)) := by
  have hdet : IsUnit (τ.map Complex.im).det := hτ.2.isUnit.map detMonoidHom
  refine iInf_congr fun mn ↦ ?_
  rw [riemannForm, re_dotProduct_mulVec_star, re_lattice, im_lattice, mulVec_mulVec,
    nonsing_inv_mul _ hdet, one_mulVec, dotProduct_comm ((τ.map im) *ᵥ _)]

end Siegel
