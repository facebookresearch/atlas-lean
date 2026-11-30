/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.GammaFundamentalSetTransport
public import MathlibExt.NumberTheory.ModularForms.FundamentalDomainExactVolume

/-!
# Integrals over fundamental sets of finite-index subgroups scale by the index

For finite-index subgroups `Γ' ≤ Γ` of `SL(2, ℤ)` containing `-1`, the integral of a `Γ`-invariant
function over `gammaFundamentalSet Γ'` is `[Γ : Γ']` times its integral over `gammaFundamentalSet Γ`
(`setIntegral_gammaFundamentalSet_of_le`). With the transport lemma, conjugate finite-index
subgroups containing `-1` have the same index in `SL(2, ℤ)` (`index_eq_of_conj`).
-/

@[expose] public section

open UpperHalfPlane MeasureTheory
open scoped MatrixGroups Modular Pointwise

namespace GammaFundamentalSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- A `Γ`-invariant function takes the same values on translates by representatives of one coset.
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem comp_inv_smul_eq_of_mk_eq {Γ : Subgroup SL(2, ℤ)} {φ : ℍ → E}
    (hφ : ∀ γ ∈ Γ, ∀ τ, φ (γ • τ) = φ τ) {a b : SL(2, ℤ)}
    (h : (QuotientGroup.mk a : SL(2, ℤ) ⧸ Γ) = QuotientGroup.mk b) (τ : ℍ) :
    φ (b⁻¹ • τ) = φ (a⁻¹ • τ) := by
  have hab : a⁻¹ * b ∈ Γ := QuotientGroup.eq.mp h
  rw [show b⁻¹ = (a⁻¹ * b)⁻¹ * a⁻¹ by group, mul_smul, hφ _ (Γ.inv_mem hab)]

-- Integrability on a translate of `𝒟`.
omit [NormedSpace ℝ E] in
theorem integrableOn_smul_fd_iff (g : SL(2, ℤ)) (φ : ℍ → E) :
    IntegrableOn φ (g • (𝒟 : Set ℍ)) ↔ IntegrableOn (fun τ => φ (g • τ)) 𝒟 := by
  rw [← Set.image_smul]
  exact (measurePreserving_smul g volume).integrableOn_image
    (Homeomorph.smul g (α := ℍ)).measurableEmbedding

-- The fundamental set of a finite-index subgroup has finite measure. Kept private: the public form
-- of this fact is `CuspForm.volume_gammaFundamentalSet_ne_top`, made public in a separate change.
private theorem volume_gammaFundamentalSet_lt_top (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    volume (gammaFundamentalSet Γ) < ⊤ := by
  have : Fintype (SL(2, ℤ) ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex
  refine (measure_iUnion_fintype_le _ _).trans_lt ?_
  simp only [measure_smul]
  exact ENNReal.sum_lt_top.mpr fun _ _ => ModularGroup.volume_fd_lt_top

-- The integral of `1` over the fundamental set of `Γ` is the index times the integral over `𝒟`.
theorem integral_one_gammaFundamentalSet (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (hΓ : (-1 : SL(2, ℤ)) ∈ Γ) :
    ∫ _ in gammaFundamentalSet Γ, (1 : ℝ) = Γ.index • ∫ _ in ModularGroup.fd, (1 : ℝ) := by
  have : Fintype (SL(2, ℤ) ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex
  rw [integral_gammaFundamentalSet_eq_finsum_integral_fd hΓ _
      (integrableOn_const (volume_gammaFundamentalSet_lt_top Γ).ne),
    finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Subgroup.index,
    Nat.card_eq_fintype_card]

end GammaFundamentalSet

open GammaFundamentalSet in
-- **Integrals over the fundamental set of a finite-index subgroup scale by the index.** For
-- finite-index subgroups `Γ' ≤ Γ` of `SL(2, ℤ)` containing `-1` and a `Γ`-invariant function `φ`
-- integrable on the fundamental set of `Γ`, the integral over the fundamental set of `Γ'` is
-- `[Γ : Γ']` times the integral over that of `Γ`.
theorem setIntegral_gammaFundamentalSet_of_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Γ' Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ'.FiniteIndex] (hle : Γ' ≤ Γ)
    (hΓ : (-1 : SL(2, ℤ)) ∈ Γ) (hΓ' : (-1 : SL(2, ℤ)) ∈ Γ') {φ : ℍ → E}
    (hφ : ∀ γ ∈ Γ, ∀ τ, φ (γ • τ) = φ τ) (hint : IntegrableOn φ (gammaFundamentalSet Γ)) :
    ∫ τ in gammaFundamentalSet Γ', φ τ = Γ'.relIndex Γ • ∫ τ in gammaFundamentalSet Γ, φ τ := by
  classical
  have : Fintype (SL(2, ℤ) ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex
  have : Fintype (SL(2, ℤ) ⧸ Γ') := Subgroup.fintypeQuotientOfFiniteIndex
  have : Fintype (Γ ⧸ Γ'.subgroupOf Γ) := Subgroup.fintypeQuotientOfFiniteIndex
  set e := Subgroup.quotientEquivProdOfLE hle
  have he : ∀ q', ((e q').1 : SL(2, ℤ) ⧸ Γ) = QuotientGroup.mk (Quotient.out q') := by
    intro q'
    induction q' using QuotientGroup.induction_on with
    | H a =>
      change (QuotientGroup.mk a : SL(2, ℤ) ⧸ Γ) = _
      rw [QuotientGroup.eq]
      exact hle (QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk a : SL(2, ℤ) ⧸ Γ')).symm)
  -- each piece of the smaller fundamental set reads off a piece of the larger one
  have hpiece : ∀ q' : SL(2, ℤ) ⧸ Γ', ∀ τ,
      φ ((Quotient.out q')⁻¹ • τ) = φ ((Quotient.out (e q').1)⁻¹ • τ) := by
    intro q' τ
    refine comp_inv_smul_eq_of_mk_eq hφ ?_ τ
    rw [QuotientGroup.out_eq', he]
  have hint' : IntegrableOn φ (gammaFundamentalSet Γ') := by
    unfold gammaFundamentalSet
    refine integrableOn_finite_iUnion.mpr fun q' => ?_
    rw [integrableOn_smul_fd_iff]
    simp_rw [hpiece q']
    rw [← integrableOn_smul_fd_iff]
    exact hint.mono_set (Set.subset_iUnion (fun q : SL(2, ℤ) ⧸ Γ =>
      (Quotient.out q)⁻¹ • (𝒟 : Set ℍ)) (e q').1)
  rw [integral_gammaFundamentalSet_eq_finsum_integral_fd hΓ' φ hint',
    integral_gammaFundamentalSet_eq_finsum_integral_fd hΓ φ hint,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp_rw [hpiece]
  rw [Fintype.sum_equiv e _ (fun p => ∫ τ in ModularGroup.fd, φ ((Quotient.out p.1)⁻¹ • τ))
    (fun _ => rfl), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ]
  rw [Finset.smul_sum]
  congr 1
  funext q
  rw [Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]

open GammaFundamentalSet in
-- **Conjugate subgroups have the same index.** If `α ∈ GL(2, ℝ)` conjugates the finite-index
-- subgroup `Γ₂` onto the finite-index subgroup `Γ₁`, both containing `-1`, then
-- `[SL(2, ℤ) : Γ₁] = [SL(2, ℤ) : Γ₂]`: integrate `1` with
-- `setIntegral_gammaFundamentalSet_comp_smul`.
theorem index_eq_of_conj {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} [Γ₁.FiniteIndex] [Γ₂.FiniteIndex]
    (h₁ : (-1 : SL(2, ℤ)) ∈ Γ₁) (h₂ : (-1 : SL(2, ℤ)) ∈ Γ₂) (α : GL (Fin 2) ℝ)
    (hα : ∀ γ ∈ Γ₂, ∃ δ ∈ Γ₁,
      α * Matrix.SpecialLinearGroup.mapGL ℝ γ = Matrix.SpecialLinearGroup.mapGL ℝ δ * α)
    (hα' : ∀ δ ∈ Γ₁, ∃ γ ∈ Γ₂,
      α * Matrix.SpecialLinearGroup.mapGL ℝ γ = Matrix.SpecialLinearGroup.mapGL ℝ δ * α) :
    Γ₁.index = Γ₂.index := by
  have h := setIntegral_gammaFundamentalSet_comp_smul h₁ h₂ α hα hα'
    (φ := fun _ => (1 : ℝ)) (fun _ _ _ => rfl)
  rw [integral_one_gammaFundamentalSet Γ₁ h₁, integral_one_gammaFundamentalSet Γ₂ h₂] at h
  have hne : ∫ _ in ModularGroup.fd, (1 : ℝ) ≠ 0 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    exact ENNReal.toReal_ne_zero.mpr ⟨ModularGroup.volume_fd_ne_zero,
      ModularGroup.volume_fd_lt_top.ne⟩
  rw [nsmul_eq_mul, nsmul_eq_mul] at h
  exact_mod_cast mul_right_cancel₀ hne h
