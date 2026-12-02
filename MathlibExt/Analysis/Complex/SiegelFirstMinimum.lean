/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.RiemannThetaDavidBound
public import MathlibExt.Analysis.Complex.SiegelFundamentalDomainBounds
public import MathlibExt.LinearAlgebra.Matrix.PosDef.MinkowskiReduced

/-!
# The first minimum of the imaginary part on Siegel's fundamental domain

For `τ` in Siegel's fundamental domain `𝔉_g` (`Siegel.fundamentalDomain`) and `Y = Im τ`, the
first minimum `λ₁(Y)` of `ℤ^g` for the norm `m ↦ √(ᵗm Y m)` satisfies `λ₁(Y)² ≥ √3 / 2`
(`Siegel.sqrt_three_div_two_le_succMin_zero`). The square `λ₁(Y)²` is
`Matrix.PosDef.succMin` at the index `0`.

The proof combines two results of the library: `Y` is reduced in the sense of Minkowski
(`Siegel.SiegelS3.isMinkowskiReduced`), so `Y_{0,0} ≤ λ₁(Y)²`
(`Matrix.IsMinkowskiReduced.diag_le_succMin`), and `Y_{0,0} ≥ √3 / 2`
(`Siegel.sqrt_three_div_two_le_im_zero_zero`).
-/

@[expose] public section

open Matrix

namespace Siegel

variable {g : ℕ}

/-- **The first minimum of `Im τ` on Siegel's fundamental domain.** Let `g ≥ 1` and let `τ` be a
point of Siegel's fundamental domain `𝔉_g` (`Siegel.fundamentalDomain`, conditions S. 1–S. 3),
with `Y = Im τ` positive definite. Let `λ₁(Y) = min_{m ∈ ℤ^g ∖ {0}} √(ᵗm Y m)` be the first
minimum of `ℤ^g` for the norm of `Y`, whose square is `Matrix.PosDef.succMin` at the index `0`.
Then

$$\lambda_1(Y)^2 \ge \frac{\sqrt 3}{2},$$

that is, `ᵗn Y n ≥ √3 / 2` for every `n ∈ ℤ^g ∖ {0}`.

Condition S. 3 says that `Y` is reduced in the sense of Minkowski
(`Siegel.SiegelS3.isMinkowskiReduced`, with the definition `Matrix.IsMinkowskiReduced`), which
gives `Y_{0,0} ≤ λ₁(Y)²` (`Matrix.IsMinkowskiReduced.diag_le_succMin`); conditions S. 1 and S. 2
give `Y_{0,0} ≥ √3 / 2` (`Siegel.sqrt_three_div_two_le_im_zero_zero`). Indices are zero-based:
`Y_{0,0}` is the entry `y_{11}`.

Source: P. Autissier, *Un lemme matriciel effectif*, read in arXiv:1104.5644v1, §3.2, p. 5 (the
bound `λ₁(Y)² ≥ √3 / 2` for a period matrix reduced in the sense of Siegel, with a reference to
J. Igusa, *Theta functions*, Grundlehren der math. Wissenschaften 194 (1972), §V.4). -/
theorem sqrt_three_div_two_le_succMin_zero [NeZero g] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ fundamentalDomain g) (hY : (τ.map Complex.im).PosDef) :
    √3 / 2 ≤ hY.succMin 0 ∧ ∀ n : Fin g → ℤ, n ≠ 0 →
      √3 / 2 ≤ (Int.cast ∘ n : Fin g → ℝ) ⬝ᵥ (τ.map Complex.im) *ᵥ (Int.cast ∘ n) := by
  have hdiag : √3 / 2 ≤ hY.succMin 0 := by
    have h := (SiegelS3.isMinkowskiReduced hτ.2.2.2).diag_le_succMin hY 0
    simp only [Fin.val_zero, zero_tsub, pow_zero, one_mul, map_apply] at h
    exact (sqrt_three_div_two_le_im_zero_zero hτ).trans h
  refine ⟨hdiag, fun n hn ↦ hdiag.trans ?_⟩
  have hg : 0 < g := Nat.pos_of_neZero g
  have h0 : (⟨0, hg⟩ : Fin g) = 0 := Fin.ext (by simp)
  have h := hY.isGreedyMinima_greedyMinVec.le_of_ne_zero hg hn
  rw [h0] at h
  exact h

end Siegel
