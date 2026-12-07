/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EisensteinSeriesGamma0Continuation
public import MathlibExt.NumberTheory.ModularForms.EpsteinSeriesInvariance

/-!
# SL₂(ℤ)-invariance of the Epstein zeta function

The Epstein zeta function of the binary form `Q_w`, that is the meromorphic continuation `Z(w, s)`
of the Epstein series, and its completion `Λ(w, s)` are invariant under `w ↦ γ w` for
`γ ∈ SL₂(ℤ)`, for every `s ∈ ℂ` (`MetaMathlibExt.epsteinZeta_smul`).
-/

@[expose] public section

open UpperHalfPlane
open scoped MatrixGroups

namespace MetaMathlibExt

-- `latticeMap γ` as a permutation of `ℤ²`: for `γ = [[a, b], [c, d]]` it is
-- `(m, n) ↦ (md + nb, mc + na)`.
def latticePerm (γ : SL(2, ℤ)) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun := latticeMap γ
  invFun := latticeMap γ⁻¹
  left_inv := latticeMap_inv_latticeMap γ
  right_inv := latticeMap_latticeMap_inv γ

-- The theta function of `Q_w` is `SL₂(ℤ)`-invariant in `w`.
lemma binaryTheta_smul (γ : SL(2, ℤ)) (w : ℍ) :
    binaryTheta ((γ • w : ℍ) : ℂ) = binaryTheta (w : ℂ) := by
  funext t
  rw [binaryTheta, binaryTheta]
  conv_rhs => rw [← (latticePerm γ).tsum_eq]
  refine tsum_congr fun p => ?_
  rw [show binaryQuadForm ((γ • w : ℍ) : ℂ) p = binaryQuadForm (w : ℂ) (latticeMap γ p) by
    simp only [binaryQuadForm, UpperHalfPlane.coe_im]; exact normSq_div_im_smul γ w p]
  rfl

-- Two `WeakFEPair`s with the same data have the same entire part.
lemma WeakFEPair.Λ₀_congr {P Q : WeakFEPair ℂ} (hf : P.f = Q.f) (hg : P.g = Q.g) (hk : P.k = Q.k)
    (hε : P.ε = Q.ε) (hf₀ : P.f₀ = Q.f₀) (hg₀ : P.g₀ = Q.g₀) : P.Λ₀ = Q.Λ₀ := by
  cases P; cases Q
  simp only at hf hg hk hε hf₀ hg₀
  subst hf hg hk hε hf₀ hg₀
  rfl

lemma binaryThetaFEPair_Λ₀_smul (γ : SL(2, ℤ)) (w : ℍ) (h₁ : 0 < ((γ • w : ℍ) : ℂ).im)
    (h₂ : 0 < (w : ℂ).im) :
    (binaryThetaFEPair ((γ • w : ℍ) : ℂ) h₁).Λ₀ = (binaryThetaFEPair (w : ℂ) h₂).Λ₀ :=
  WeakFEPair.Λ₀_congr (binaryTheta_smul γ w) (binaryTheta_smul γ w) rfl rfl rfl rfl

/-- **SL₂(ℤ)-invariance of the Epstein zeta function.** For `γ ∈ SL₂(ℤ)`, `w` in the upper
half-plane and every `s ∈ ℂ`, the meromorphic continuation `Z(w, s)` of the Epstein series of
`Q_w(m, n) = |m + nw|² / Im w` and its completion `Λ(w, s)` satisfy
`Λ(γ w, s) = Λ(w, s)` and `Z(γ w, s) = Z(w, s)`. Here `Λ` and `Z` are `completedEpsteinZeta'` and
`epsteinZeta'`, the functions `completedEpsteinZeta` and `epsteinZeta` extended by `0` off the
upper half-plane.

`Q_{γ w}(m, n) = Q_w(latticeMap γ (m, n))` (`normSq_div_im_smul`), where
`latticeMap γ (m, n) = (md + nb, mc + na)` for `γ = [[a, b], [c, d]]`. As `latticeMap γ` permutes
`ℤ²`, the theta functions `Θ_{γ w}` and `Θ_w` coincide; `Λ` and `Z` are built from the theta
function alone (`binaryThetaFEPair`), so they coincide too. On `Re s > 1` this is the reindexing of
the Epstein series (`epsteinSeries_smul`); here it holds for all `s` without analytic continuation.
The proof here is worked out from the theta function. -/
theorem epsteinZeta_smul (γ : SL(2, ℤ)) (w : ℍ) (s : ℂ) :
    completedEpsteinZeta' ((γ • w : ℍ) : ℂ) s = completedEpsteinZeta' (w : ℂ) s ∧
    epsteinZeta' ((γ • w : ℍ) : ℂ) s = epsteinZeta' (w : ℂ) s := by
  have h₁ : 0 < ((γ • w : ℍ) : ℂ).im := (γ • w).im_pos
  have h₂ : 0 < (w : ℂ).im := w.im_pos
  rw [completedEpsteinZeta'_of_pos h₁, completedEpsteinZeta'_of_pos h₂, epsteinZeta'_of_pos h₁,
    epsteinZeta'_of_pos h₂, completedEpsteinZeta_eq, completedEpsteinZeta_eq]
  unfold epsteinZeta
  rw [binaryThetaFEPair_Λ₀_smul γ w h₁ h₂]
  exact ⟨rfl, rfl⟩

end MetaMathlibExt
