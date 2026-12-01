/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.NumberTheory.ModularForms.NormTrace
public import MathlibExt.NumberTheory.ModularForms.GammaFundamentalSetIndex
public import MathlibExt.NumberTheory.ModularForms.GammaFundamentalSetTransport
public import MathlibExt.NumberTheory.ModularForms.NewSubspaceGamma0
public import MathlibExt.NumberTheory.ModularForms.PeterssonPositive
public import MathlibExt.NumberTheory.ModularForms.PeterssonProperties
public import MathlibExt.NumberTheory.ModularForms.PeterssonSlashMove

/-!
# The trace of a new form to a lower level vanishes

For `M ∣ N` with `M ≠ N` and a cusp form `f` of weight `2` in the new subspace of `S₂(Γ₀(N))`
(`CuspForm.newSubmoduleGamma0`), the trace `Tr^N_M f = ∑ f ∣ γ` over `Γ₀(N) \ Γ₀(M)`
(Mathlib's `CuspForm.trace`) is `0`
(`CuspForm.trace_eq_zero_of_dvd_of_ne_of_mem_newSubmoduleGamma0`).

Write `G = Tr^N_M f` and `H = ±Γ(N)`, a normal subgroup of `SL(2, ℤ)` contained in `Γ₀(N)`. On the
fundamental set of `H`, `⟨G, G⟩ = ∑ ⟨f ∣ γ, G ∣ γ⟩`, and each term integrates to
`∫_{D_H} ⟨f, G⟩` since `γ` normalizes `H`. Up to positive indices, the two ends are `⟨G, G⟩` at
level `M` and `⟨f, G⟩` at level `N`. The second is `0` because `G`, seen at level `N`, is old, so
`⟨G, G⟩ = 0` and `G = 0`.

## References

* W. Stein, *Newforms and Euler Products*, Math 252 lecture notes (2003), Remark 11.1.7, p. 96:
  the new subspace as an intersection of kernels of trace maps (statement, attributed there to
  Li).
* S. V. Deo and A. Medvedovsky, *Newforms mod p in squarefree level with applications to
  Monsky's Hecke-stable filtration*, arXiv:1808.04588v2 (2018), Proposition 6.3, pp. 11–12: the
  `ℓ`-new forms of level `Nℓ`, `ℓ ∤ N`, are the forms in the kernels of `Tr_ℓ` and `Tr_ℓ W_ℓ`
  (statement, attributed there to Serre).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory UpperHalfPlane Matrix CongruenceSubgroup ModularForm
open scoped MatrixGroups

namespace CuspForm

variable {M N : ℕ}

-- For `M ∣ N`, `M ≠ N` and `f` in the new subspace of `S₂(Γ₀(N))`, the trace of `f` to
-- `S₂(Γ₀(M))` is `0`.
theorem trace_eq_zero_of_dvd_of_ne_of_mem_newSubmoduleGamma0 [NeZero N] [NeZero M] (hMN : M ∣ N)
    (hM : M ≠ N) {f : CuspForm (Gamma0 N) 2} (hf : f ∈ newSubmoduleGamma0 N 2) :
    CuspForm.trace (Subgroup.map (SpecialLinearGroup.mapGL ℝ) (Gamma0 M)) f = 0 := by
  obtain ⟨G, hG⟩ : ∃ G, G = CuspForm.trace (Subgroup.map (SpecialLinearGroup.mapGL ℝ)
      (Gamma0 M)) f := ⟨_, rfl⟩
  let : Fintype (↥(Subgroup.map (SpecialLinearGroup.mapGL ℝ) (Gamma0 M)) ⧸
      (Subgroup.map (SpecialLinearGroup.mapGL ℝ) (Gamma0 N)).subgroupOf
        (Subgroup.map (SpecialLinearGroup.mapGL ℝ) (Gamma0 M))) := Fintype.ofFinite _
  have hcoe : (⇑G : ℍ → ℂ) = ∑ q, SlashInvariantForm.quotientFunc f q := hG ▸ coe_trace _ f
  rw [← hG]
  -- `G` seen at level `N` is old, so it is orthogonal to `f`.
  have h1 : 1 * M ∣ N := by rwa [one_mul]
  have hG' : (⇑(rescaleLin h1 2 G) : ℍ → ℂ) = ⇑G := by
    rw [rescaleLin_eq_levelInclusionLin h1 hMN, coe_levelInclusionLin_apply]
  have h0 : petersson f (rescaleLin h1 2 G) = 0 :=
    petersson_eq_zero_of_mem_newSubmoduleGamma0_of_mem_oldSubmoduleGamma0 hf
      (rescaleLin_mem_oldSubmoduleGamma0 h1 hM G)
  -- The group `H = ±Γ(N)`.
  set H := (Gamma N).adjoinNegOne
  have hHN : H ≤ Gamma0 N := by
    have key : ∀ γ : SL(2, ℤ), γ ∈ Gamma N → γ ∈ Gamma0 N := fun γ hγ => Gamma0_mem.2 (by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma_mem.1 hγ).2.2.1)
    rintro γ (hγ | hγ)
    · exact key γ hγ
    · simpa using neg_mem_Gamma0 (key _ hγ)
  have hHM : H ≤ Gamma0 M := hHN.trans (Gamma0_le_Gamma0_of_dvd hMN)
  have hH1 : (-1 : SL(2, ℤ)) ∈ H := Subgroup.neg_one_mem_adjoinNegOne _
  have hHn : H.Normal := inferInstance
  have hdet : ∀ γ : SL(2, ℤ),
      (0 : ℝ) < (GeneralLinearGroup.det (SpecialLinearGroup.mapGL ℝ γ) : ℝ) := fun γ => by
    rw [SpecialLinearGroup.det_mapGL, Units.val_one]
    exact one_pos
  have hinvN : ∀ (F : CuspForm (Gamma0 N) 2) {γ : SL(2, ℤ)}, γ ∈ Gamma0 N →
      ⇑F ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ γ = ⇑F := fun F _ hγ =>
    SlashInvariantFormClass.slash_action_eq F _ (Subgroup.mem_map_of_mem _ hγ)
  have hinvM : ∀ {γ : SL(2, ℤ)}, γ ∈ Gamma0 M →
      ⇑G ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ γ = ⇑G := fun hγ =>
    SlashInvariantFormClass.slash_action_eq G _ (Subgroup.mem_map_of_mem _ hγ)
  -- The terms of the trace are the `f ∣ γ`, `γ ∈ Γ₀(M)`.
  have hq : ∀ q, ∃ γ ∈ Gamma0 M, SlashInvariantForm.quotientFunc
      (ℋ := Subgroup.map (SpecialLinearGroup.mapGL ℝ) (Gamma0 M)) f q =
        ⇑f ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ γ := by
    intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.1 hx
    refine ⟨γ⁻¹, inv_mem hγ, ?_⟩
    rw [map_inv]
    exact SlashInvariantForm.quotientFunc_mk f _
  -- Each term integrates to a multiple of `⟨f, G⟩ = 0`.
  have hterm : ∀ q, ∫ τ in gammaFundamentalSet H, UpperHalfPlane.petersson 2
      (SlashInvariantForm.quotientFunc
        (ℋ := Subgroup.map (SpecialLinearGroup.mapGL ℝ) (Gamma0 M)) f q) ⇑G τ = 0 := by
    intro q
    obtain ⟨γ, hγ, e⟩ := hq q
    calc ∫ τ in gammaFundamentalSet H,
          UpperHalfPlane.petersson 2 (SlashInvariantForm.quotientFunc f q) ⇑G τ
        = ∫ τ in gammaFundamentalSet H, UpperHalfPlane.petersson 2 ⇑f ⇑(rescaleLin h1 2 G)
            (SpecialLinearGroup.mapGL ℝ γ • τ) := by
          congr 1
          funext τ
          rw [e, ← hinvM hγ, ← hG', petersson_slash_of_det_pos (hdet γ)]
      _ = ∫ τ in gammaFundamentalSet H,
            UpperHalfPlane.petersson 2 ⇑f ⇑(rescaleLin h1 2 G) τ :=
          (setIntegral_gammaFundamentalSet_comp_smul hH1 hH1 (SpecialLinearGroup.mapGL ℝ γ)
            (fun δ h => ⟨_, hHn.conj_mem δ h γ, by simp [map_mul, mul_assoc]⟩)
            (fun δ h => ⟨_, hHn.conj_mem δ h γ⁻¹, by simp [map_mul, mul_assoc]⟩)
            (fun δ hδ τ => by
              rw [← petersson_slash_SL]; simp only [SL_slash]
              exact congrArg (fun φ => φ τ) (congrArg₂ (UpperHalfPlane.petersson 2)
                (hinvN f (hHN hδ)) (hinvN _ (hHN hδ))))).symm
      _ = H.relIndex (Gamma0 N) • petersson f (rescaleLin h1 2 G) := by
          rw [petersson_eq_integral]
          exact setIntegral_gammaFundamentalSet_of_le hHN (Gamma0_mem.2 (by simp)) hH1
            (fun δ hδ τ => by
              rw [← petersson_slash_SL]; simp only [SL_slash]
              exact congrArg (fun φ => φ τ)
                (congrArg₂ (UpperHalfPlane.petersson 2) (hinvN f hδ) (hinvN _ hδ)))
            (petersson_eq_integral_gammaFundamentalSet f _).1
      _ = 0 := by rw [h0, smul_zero]
  -- Hence `∫_{D_H} ⟨G, G⟩ = 0`.
  have hsum : ∫ τ in gammaFundamentalSet H, UpperHalfPlane.petersson 2 ⇑G ⇑G τ = 0 := by
    have hpt : UpperHalfPlane.petersson 2 ⇑G ⇑G = fun τ => ∑ q,
        UpperHalfPlane.petersson 2 (SlashInvariantForm.quotientFunc
          (ℋ := Subgroup.map (SpecialLinearGroup.mapGL ℝ) (Gamma0 M)) f q) ⇑G τ := by
      funext τ
      simp only [UpperHalfPlane.petersson]
      nth_rw 1 [hcoe]
      simp only [Finset.sum_apply, map_sum, Finset.sum_mul]
    rw [hpt, integral_finsetSum _ fun q _ => by
      obtain ⟨γ, hγ, e⟩ := hq q
      rw [e, ← hinvM hγ, ← hG']
      exact integrableOn_petersson_slash f _ (hdet γ) (hdet γ) H]
    exact Finset.sum_eq_zero fun q _ => hterm q
  -- `∫_{D_H} ⟨G, G⟩` is a positive multiple of `⟨G, G⟩`.
  have hGG : petersson G G = 0 := by
    have I1 : ∫ τ in gammaFundamentalSet H, UpperHalfPlane.petersson 2 ⇑G ⇑G τ =
        H.relIndex (Gamma0 M) • petersson G G := by
      rw [petersson_eq_integral]
      exact setIntegral_gammaFundamentalSet_of_le hHM (Gamma0_mem.2 (by simp)) hH1
        (fun δ hδ τ => by
          rw [← petersson_slash_SL]; simp only [SL_slash]
          exact congrArg (fun φ => φ τ)
            (congrArg₂ (UpperHalfPlane.petersson 2) (hinvM hδ) (hinvM hδ)))
        (petersson_eq_integral_gammaFundamentalSet G G).1
    have hr : H.relIndex (Gamma0 M) ≠ 0 := by
      have h := Subgroup.relIndex_mul_index hHM
      exact left_ne_zero_of_mul (h ▸ Subgroup.FiniteIndex.index_ne_zero)
    have h2 := I1.symm.trans hsum
    rw [nsmul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 hr)
  by_contra hne
  have h3 := (petersson_self_pos hne).2
  rw [hGG] at h3
  exact lt_irrefl _ h3

end CuspForm

end
