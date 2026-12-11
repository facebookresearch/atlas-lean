/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Avocado
-/
module

public import MathlibExt.Algebra.Homology.LinearHomCochainPairingHeterogeneousBasic

/-!
# Tensor descriptors and values of Hom cochain pairings

Let R be a commutative ring and work with nonnegative chain complexes and
coefficient modules of carrier universe u. For φ : K₁,p → M₁,
ψ : K₂,q → M₂, μ : M₁ ⊗[R] M₂ → M₃, and p + q = n, the tensor descriptor
from (K₁ ⊗ K₂)_n to M₃ is μ ∘ (φ ⊗ ψ) on the (p, q) summand and zero
elsewhere. It is natural under chain maps into K₁ and K₂ and under
identifications of the total degree.

A comparison from Hom_R(L; M) to Hom_R(K; N), determined by
f : K → L and a : M → N, sends φ to a ∘ φ ∘ f. Compatible coefficient
associativity diagrams identify the two ternary descriptors after the
tensor associator. A chain map ε : Kᵤ → R[0] and a coefficient map R → U
give a degree-zero cocycle; compatible counit and coefficient unit diagrams
make its left and right pairings equal to the input cochain after the
specified source and coefficient comparisons.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

universe u

namespace HomologicalComplex.LinearHomCochainPairingHeterogeneous

variable (R : Type u) [CommRing R]

/-- Compatibility name for the generic descriptor; no separate descriptor is constructed. -/
noncomputable abbrev heterogeneousLinearHomPairingDescOfEq
    {K₁ K₂ : ChainComplex (ModuleCat.{u} R) ℕ} [HasTensor K₁ K₂]
    {M₁ M₂ M₃ : ModuleCat.{u} R}
    (μ : M₁ ⊗ M₂ ⟶ M₃) (p q n : ℕ) (hpq : p + q = n)
    (φ : K₁.X p ⟶ M₁) (ψ : K₂.X q ⟶ M₂) :
    (tensorObj K₁ K₂).X n ⟶ M₃ :=
  linearYonedaPairingDescOfEq (ModuleCat.{u} R) μ p q n hpq φ ψ

private lemma linearHomPairingDesc_eq_generic
    {K₁ K₂ : ChainComplex (ModuleCat.{u} R) ℕ} [HasTensor K₁ K₂]
    {M₁ M₂ M₃ : ModuleCat.{u} R}
    (μ : M₁ ⊗ M₂ ⟶ M₃) (p q : ℕ)
    (φ : K₁.X p ⟶ M₁) (ψ : K₂.X q ⟶ M₂) :
    linearHomPairingDesc R μ p q φ ψ =
      linearYonedaPairingDescOfEq (ModuleCat.{u} R) μ p q (p + q) rfl φ ψ := rfl

lemma heterogeneousLinearHomPairingDesc_left_unit
    {Kᵤ K : ChainComplex (ModuleCat.{u} R) ℕ}
    {U M L : ModuleCat.{u} R}
    (ε : Kᵤ ⟶ 𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ))
    (e : 𝟙_ (ModuleCat.{u} R) ⟶ U) (μ : U ⊗ M ⟶ L) (a : L ⟶ M)
    (hμ : (e ▷ M) ≫ μ ≫ a = (λ_ M).hom)
    (q : ℕ) (φ : K.X q ⟶ M) :
    linearYonedaPairingDescOfEq (ModuleCat.{u} R) μ 0 q q (Nat.zero_add q)
        (linearHomCochainUnitOfCounit R Kᵤ ε U e) φ ≫ a =
      (ε ▷ K).f q ≫ (λ_ K).hom.f q ≫ φ := by
  dsimp only [linearHomCochainUnitOfCounit]
  apply mapBifunctor.hom_ext
  intro i j h
  rw [ιTensorObj_comp_linearYonedaPairingDescOfEq_assoc]
  change _ = ιTensorObj Kᵤ K i j q h ≫
    (tensorHom ε (𝟙 K)).f q ≫ (λ_ K).hom.f q ≫ φ
  rw [ι_mapBifunctorMap_assoc]
  by_cases hi : i = 0
  · subst i
    have hj : j = q := by simpa using h
    subst j
    rw [show h = Nat.zero_add q from Subsingleton.elim _ _]
    simp only [dite_eq_left]
    have hunitor :
        ιTensorObj (𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ)) K
              0 q q (Nat.zero_add q) ≫ (λ_ K).hom.f q =
          ((singleObjXSelf (ComplexShape.down ℕ) 0
              (𝟙_ (ModuleCat.{u} R))).hom ▷ K.X q) ≫
            (λ_ (K.X q)).hom := by
      rw [← cancel_epi ((singleObjXSelf (ComplexShape.down ℕ) 0
        (𝟙_ (ModuleCat.{u} R))).inv ▷ K.X q)]
      rw [← cancel_epi (λ_ (K.X q)).inv]
      slice_lhs 1 3 => erw [← leftUnitor'_inv]
      have hhom : (λ_ K).hom.f q = (leftUnitor' K).hom q := rfl
      rw [hhom]
      simp
    simp only [curriedTensor_obj_obj, curriedTensor_map_app, id_f,
      curriedTensor_obj_map, whiskerLeft_id, Category.id_comp]
    slice_rhs 2 3 => erw [hunitor]
    rw [MonoidalCategory.tensorHom_def_assoc]
    rw [MonoidalCategory.comp_whiskerRight_assoc,
      MonoidalCategory.comp_whiskerRight_assoc]
    rw [← MonoidalCategory.whisker_exchange_assoc]
    simp only [Category.assoc]
    rw [hμ]
    slice_lhs 3 4 => rw [MonoidalCategory.leftUnitor_naturality]
  · simp only [dite_eq_right hi]
    have hε : ε.f i = 0 := by
      apply (isZero_single_obj_X (ComplexShape.down ℕ) 0
        (𝟙_ (ModuleCat.{u} R)) i hi).eq_of_tgt
    rw [hε, Functor.map_zero]
    simp

lemma linearHomCochainPair_left_unit_apply
    {Kᵤ K Kₗ : ChainComplex (ModuleCat.{u} R) ℕ}
    {U M L : ModuleCat.{u} R}
    (Δ : Kₗ ⟶ Kᵤ ⊗ K)
    (ε : Kᵤ ⟶ 𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ))
    (c : K ⟶ Kₗ)
    (e : 𝟙_ (ModuleCat.{u} R) ⟶ U) (μ : U ⊗ M ⟶ L) (a : L ⟶ M)
    (hΔ : c ≫ Δ ≫ (ε ▷ K) ≫ (λ_ K).hom = 𝟙 K)
    (hμ : (e ▷ M) ≫ μ ≫ a = (λ_ M).hom)
    (q : ℕ) (φ : K.X q ⟶ M) :
    (((linearHomCochainComplex R K M).XIsoOfEq (Nat.zero_add q)).hom).hom
        (((linearHomCochainComparison R c a).f (0 + q)).hom
          (((linearHomCochainGradedPairing R Δ μ).pair 0 q).hom
            (linearHomCochainUnitOfCounit R Kᵤ ε U e ⊗ₜ[R] φ))) = φ := by
  erw [linearHomCochainGradedPairing_pair, linearHomCochainPair_tmul,
    linearYonedaCochainComparison_f_apply,
    linearYonedaCochainComplex_XIsoOfEq_hom_apply]
  change (K.XIsoOfEq (Nat.zero_add q).symm).hom ≫
      (c ≫ Δ).f (0 + q) ≫
        linearHomPairingDesc R μ 0 q
          (linearHomCochainUnitOfCounit R Kᵤ ε U e) φ ≫ a = φ
  dsimp only [linearHomPairingDesc, linearHomCochainUnitOfCounit]
  rw [XIsoOfEq_comp_linearYonedaPairingDesc_assoc (ModuleCat.{u} R)
    (c ≫ Δ) μ 0 q q (Nat.zero_add q).symm
    (ε.f 0 ≫ (singleObjXSelf (ComplexShape.down ℕ) 0
      (𝟙_ (ModuleCat.{u} R))).hom ≫ e) φ]
  have hunit := heterogeneousLinearHomPairingDesc_left_unit R ε e μ a hμ q φ
  dsimp only [linearHomCochainUnitOfCounit] at hunit
  rw [hunit]
  change c.f q ≫ Δ.f q ≫ (ε ▷ K).f q ≫ (λ_ K).hom.f q ≫ φ = φ
  have hΔq := congrArg (fun f => f.f q) hΔ
  dsimp only [HomologicalComplex.comp_f] at hΔq
  simpa only [Category.assoc, id_f, Category.id_comp] using
    congrArg (fun f => f ≫ φ) hΔq

lemma heterogeneousLinearHomPairingDesc_right_unit
    {K Kᵤ : ChainComplex (ModuleCat.{u} R) ℕ}
    {M U L : ModuleCat.{u} R}
    (ε : Kᵤ ⟶ 𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ))
    (e : 𝟙_ (ModuleCat.{u} R) ⟶ U) (μ : M ⊗ U ⟶ L) (a : L ⟶ M)
    (hμ : (M ◁ e) ≫ μ ≫ a = (ρ_ M).hom)
    (p : ℕ) (φ : K.X p ⟶ M) :
    linearYonedaPairingDescOfEq (ModuleCat.{u} R) μ p 0 p (Nat.add_zero p) φ
        (linearHomCochainUnitOfCounit R Kᵤ ε U e) ≫ a =
      (K ◁ ε).f p ≫ (ρ_ K).hom.f p ≫ φ := by
  dsimp only [linearHomCochainUnitOfCounit]
  apply mapBifunctor.hom_ext
  intro i j h
  rw [ιTensorObj_comp_linearYonedaPairingDescOfEq_assoc]
  change _ = ιTensorObj K Kᵤ i j p h ≫
    (tensorHom (𝟙 K) ε).f p ≫ (ρ_ K).hom.f p ≫ φ
  rw [ι_mapBifunctorMap_assoc]
  by_cases hi : i = p
  · subst i
    have hj : j = 0 := by
      change p + j = p at h
      omega
    subst j
    rw [show h = Nat.add_zero p from Subsingleton.elim _ _]
    simp only [dite_eq_left]
    have hunitor :
        ιTensorObj K (𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ))
              p 0 p (Nat.add_zero p) ≫ (ρ_ K).hom.f p =
          (K.X p ◁ (singleObjXSelf (ComplexShape.down ℕ) 0
              (𝟙_ (ModuleCat.{u} R))).hom) ≫
            (ρ_ (K.X p)).hom := by
      rw [← cancel_epi (K.X p ◁
        (singleObjXSelf (ComplexShape.down ℕ) 0
          (𝟙_ (ModuleCat.{u} R))).inv)]
      rw [← cancel_epi (ρ_ (K.X p)).inv]
      slice_lhs 1 3 => erw [← rightUnitor'_inv]
      have hhom : (ρ_ K).hom.f p = (rightUnitor' K).hom p := rfl
      rw [hhom]
      simp
    simp only [curriedTensor_obj_obj, curriedTensor_map_app, id_f,
      curriedTensor_obj_map, id_whiskerRight, Category.id_comp]
    slice_rhs 2 3 => erw [hunitor]
    rw [MonoidalCategory.tensorHom_def_assoc]
    rw [MonoidalCategory.whiskerLeft_comp_assoc,
      MonoidalCategory.whiskerLeft_comp_assoc]
    rw [← MonoidalCategory.whisker_exchange_assoc,
      ← MonoidalCategory.whisker_exchange_assoc]
    simp only [Category.assoc]
    rw [hμ]
    slice_lhs 3 4 => rw [MonoidalCategory.rightUnitor_naturality]
  · have hj : j ≠ 0 := by
      intro hj
      subst j
      apply hi
      simpa using h
    simp only [dite_eq_right hi]
    have hε : ε.f j = 0 := by
      apply (isZero_single_obj_X (ComplexShape.down ℕ) 0
        (𝟙_ (ModuleCat.{u} R)) j hj).eq_of_tgt
    rw [hε, Functor.map_zero]
    simp

lemma linearHomCochainPair_right_unit_apply
    {K Kᵤ Kₗ : ChainComplex (ModuleCat.{u} R) ℕ}
    {M U L : ModuleCat.{u} R}
    (Δ : Kₗ ⟶ K ⊗ Kᵤ)
    (ε : Kᵤ ⟶ 𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ))
    (c : K ⟶ Kₗ)
    (e : 𝟙_ (ModuleCat.{u} R) ⟶ U) (μ : M ⊗ U ⟶ L) (a : L ⟶ M)
    (hΔ : c ≫ Δ ≫ (K ◁ ε) ≫ (ρ_ K).hom = 𝟙 K)
    (hμ : (M ◁ e) ≫ μ ≫ a = (ρ_ M).hom)
    (p : ℕ) (φ : K.X p ⟶ M) :
    (((linearHomCochainComplex R K M).XIsoOfEq (Nat.add_zero p)).hom).hom
        (((linearHomCochainComparison R c a).f (p + 0)).hom
          (((linearHomCochainGradedPairing R Δ μ).pair p 0).hom
            (φ ⊗ₜ[R] linearHomCochainUnitOfCounit R Kᵤ ε U e))) = φ := by
  erw [linearHomCochainGradedPairing_pair, linearHomCochainPair_tmul,
    linearYonedaCochainComparison_f_apply]
  change c.f p ≫ Δ.f p ≫ linearHomPairingDesc R μ p 0 φ
      (linearHomCochainUnitOfCounit R Kᵤ ε U e) ≫ a = φ
  dsimp only [linearHomCochainUnitOfCounit]
  rw [linearHomPairingDesc_eq_generic]
  simp only [Nat.add_zero]
  have hunit := heterogeneousLinearHomPairingDesc_right_unit R ε e μ a hμ p φ
  dsimp only [linearHomCochainUnitOfCounit] at hunit
  rw [hunit]
  have hΔp := congrArg (fun f => f.f p) hΔ
  dsimp only [HomologicalComplex.comp_f] at hΔp
  simpa only [Category.assoc, id_f, Category.id_comp] using
    congrArg (fun f => f ≫ φ) hΔp

end HomologicalComplex.LinearHomCochainPairingHeterogeneous
