/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveCocycleProduct
public import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexProductLinear

/-!
# Naturality, units and associativity of computed Ext products

The quotient product through supplied injective resolutions respects actual maps of
the three objects and actual maps of the corresponding resolutions. Compatibility
at the middle resolution follows from the uniquely earned KI lift and the augmentation
square of a native injective-resolution morphism.

The actual augmentation cocycle is the degree-zero unit. Associativity in nonnegative
degrees follows from the already proved native Ext comparison in one standard Ext
universe. The statement itself requires no Ext-smallness hypothesis: only the provided
resolutions and the abelian category are inputs.
-/

@[expose] public section

noncomputable section

open CategoryTheory CochainComplex HomComplex

universe u v

namespace CochainComplex.HomComplex.CohomologyClass

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {K K' L M : CochainComplex C ℤ}

/-- The KI-earned lift commutes with an already descended product in its first
argument. The proof uses raw precomposition injectivity and product naturality;
the target complexes are K-injective and no Ext chart is used. -/
theorem liftClassOfQuasiIso_product (η : K' ⟶ K) [QuasiIso η]
    [L.IsKInjective] [M.IsKInjective] {a b c : ℤ}
    (σ : CohomologyClass K' L a) (τ : CohomologyClass L M b) (h : a + b = c) :
    liftClassOfQuasiIso η (σ.comp τ h) = (liftClassOfQuasiIso η σ).comp τ h := by
  apply (precomp_bijective_of_quasiIso (L := M) η c).injective
  rw [precomp_liftClassOfQuasiIso, precomp_product, precomp_liftClassOfQuasiIso]

end CochainComplex.HomComplex.CohomologyClass

namespace CategoryTheory.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X X' Y Y' Z Z' T : C}

/-- Precomposition at the first object commutes with the computed quotient product.
The source map is the native degree-zero singleton map of the given morphism. -/
theorem cohomologyClassProduct_source_map (IY : InjectiveResolution Y)
    (IZ : InjectiveResolution Z) (f : X' ⟶ X) {a b c : ℤ}
    (σ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) IY.cochainComplex a)
    (τ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Y) IZ.cochainComplex b)
    (h : a + b = c) :
    cohomologyClassProduct IY IZ
        (CohomologyClass.precomp ((CochainComplex.singleFunctor C 0).map f) σ) τ h =
      CohomologyClass.precomp ((CochainComplex.singleFunctor C 0).map f)
        (cohomologyClassProduct IY IZ σ τ h) :=
  (CohomologyClass.precomp_product ((CochainComplex.singleFunctor C 0).map f)
    σ (CohomologyClass.liftClassOfQuasiIso IY.ι' τ) h).symm

/-- A supplied native morphism of target injective resolutions commutes with the
computed product. The lifted second class respects this actual target map. -/
theorem cohomologyClassProduct_target_map (IY : InjectiveResolution Y)
    (IZ : InjectiveResolution Z) (IZ' : InjectiveResolution Z') {g : Z ⟶ Z'}
    (ψ : Hom IZ IZ' g) {a b c : ℤ}
    (σ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) IY.cochainComplex a)
    (τ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Y) IZ.cochainComplex b)
    (h : a + b = c) :
    cohomologyClassProduct IY IZ' σ (CohomologyClass.postcomp ψ.hom' τ) h =
      CohomologyClass.postcomp ψ.hom' (cohomologyClassProduct IY IZ σ τ h) := by
  rw [cohomologyClassProduct, CohomologyClass.liftClassOfQuasiIso_postcomp]
  exact (CohomologyClass.product_postcomp σ
    (CohomologyClass.liftClassOfQuasiIso IY.ι' τ) ψ.hom' h).symm

/-- A supplied native morphism of middle injective resolutions can be moved from
postcomposition of the first class to precomposition of the second class. Its actual
augmentation square, rather than an assumed comparison isomorphism, earns the lift law. -/
theorem cohomologyClassProduct_middle_map (IY : InjectiveResolution Y)
    (IY' : InjectiveResolution Y') (IZ : InjectiveResolution Z) {f : Y ⟶ Y'}
    (φ : Hom IY IY' f) {a b c : ℤ}
    (σ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) IY.cochainComplex a)
    (τ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Y') IZ.cochainComplex b)
    (h : a + b = c) :
    cohomologyClassProduct IY' IZ (CohomologyClass.postcomp φ.hom' σ) τ h =
      cohomologyClassProduct IY IZ σ
        (CohomologyClass.precomp ((CochainComplex.singleFunctor C 0).map f) τ) h := by
  rw [cohomologyClassProduct, cohomologyClassProduct,
    CohomologyClass.product_middle_map]
  congr 1
  exact (CohomologyClass.liftClassOfQuasiIso_comm_square IY.ι' IY'.ι'
    ((CochainComplex.singleFunctor C 0).map f) φ.hom' φ.ι'_comp_hom' τ).symm

/-- Changing only the supplied middle resolution along an actual morphism over the
identity preserves the computed quotient product, after its canonical class transport. -/
theorem cohomologyClassProduct_middle_resolution (IY IY' : InjectiveResolution Y)
    (IZ : InjectiveResolution Z) (φ : Hom IY IY' (𝟙 Y)) {a b c : ℤ}
    (σ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) IY.cochainComplex a)
    (τ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Y) IZ.cochainComplex b)
    (h : a + b = c) :
    cohomologyClassProduct IY' IZ (CohomologyClass.postcomp φ.hom' σ) τ h =
      cohomologyClassProduct IY IZ σ τ h := by
  simpa only [Functor.map_id, CohomologyClass.precomp_id, AddMonoidHom.id_apply] using
    cohomologyClassProduct_middle_map IY IY' IZ φ σ τ h

/-- The actual augmentation cocycle of the middle resolution is a left degree-zero
unit for computed quotient composition. -/
theorem cohomologyClassProduct_augmentation_left (IY : InjectiveResolution Y)
    (IZ : InjectiveResolution Z) {b : ℤ}
    (τ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Y) IZ.cochainComplex b) :
    cohomologyClassProduct IY IZ (CohomologyClass.mk (Cocycle.ofHom IY.ι'))
        τ (zero_add b) = τ := by
  rw [cohomologyClassProduct, CohomologyClass.mk_ofHom_comp,
    CohomologyClass.precomp_liftClassOfQuasiIso]

/-- The actual augmentation cocycle of the target resolution is a right degree-zero
unit. KI injectivity forces its lifted class to be the native identity class. -/
theorem cohomologyClassProduct_augmentation_right (IY : InjectiveResolution Y)
    {a : ℤ}
    (σ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) IY.cochainComplex a) :
    cohomologyClassProduct IY IY σ (CohomologyClass.mk (Cocycle.ofHom IY.ι'))
        (add_zero a) = σ := by
  have hunit : CohomologyClass.precomp IY.ι'
      (CohomologyClass.mk (Cocycle.ofHom (𝟙 IY.cochainComplex))) =
        CohomologyClass.mk (Cocycle.ofHom IY.ι') := by
    rw [CohomologyClass.precomp_mk]
    congr 1
    apply Cocycle.ext
    simp
  have hlift := CohomologyClass.liftClassOfQuasiIso_unique IY.ι'
    (CohomologyClass.mk (Cocycle.ofHom IY.ι'))
    (CohomologyClass.mk (Cocycle.ofHom (𝟙 IY.cochainComplex))) hunit
  rw [cohomologyClassProduct, ← hlift, CohomologyClass.comp_mk_id]

/-- Products computed through three actual injective resolutions are associative in
nonnegative degrees. The proof chooses standard Ext only as a common comparison target;
the statement adds no smallness or desired-isomorphism hypothesis. -/
theorem cohomologyClassProduct_assoc (IY : InjectiveResolution Y)
    (IZ : InjectiveResolution Z) (IT : InjectiveResolution T)
    {a b c ab bc abc : ℕ}
    (σ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) IY.cochainComplex a)
    (τ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Y) IZ.cochainComplex b)
    (υ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Z) IT.cochainComplex c)
    (hab : a + b = ab) (hbc : b + c = bc) (h : a + b + c = abc) :
    cohomologyClassProduct IZ IT
        (cohomologyClassProduct IY IZ σ τ (show (a : ℤ) + b = ab by omega)) υ
        (show (ab : ℤ) + c = abc by omega) =
      cohomologyClassProduct IY IT σ
        (cohomologyClassProduct IZ IT τ υ (show (b : ℤ) + c = bc by omega))
        (show (a : ℤ) + bc = abc by omega) := by
  letI : HasExt.{max u v} C := HasExt.standard C
  apply (IT.extEquivCohomologyClass (X := X) (n := abc)).symm.injective
  rw [cohomologyClassProduct_ext, cohomologyClassProduct_ext,
    cohomologyClassProduct_ext, cohomologyClassProduct_ext]
  exact CategoryTheory.Abelian.Ext.comp_assoc
    (IY.extEquivCohomologyClass.symm σ) (IZ.extEquivCohomologyClass.symm τ)
    (IT.extEquivCohomologyClass.symm υ) hab hbc h

/-- The computed quotient product is associative in all integer degrees. Here the
proof is entirely in the native raw quotient: its product law and the uniquely earned
KI lift suffice. This includes degree zero and negative predecessor degrees. -/
theorem cohomologyClassProduct_assoc_int (IY : InjectiveResolution Y)
    (IZ : InjectiveResolution Z) (IT : InjectiveResolution T)
    {a b c ab bc abc : ℤ}
    (σ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) IY.cochainComplex a)
    (τ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Y) IZ.cochainComplex b)
    (υ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Z) IT.cochainComplex c)
    (hab : a + b = ab) (hbc : b + c = bc) (h : a + b + c = abc) :
    cohomologyClassProduct IZ IT (cohomologyClassProduct IY IZ σ τ hab) υ
        (show ab + c = abc by omega) =
      cohomologyClassProduct IY IT σ (cohomologyClassProduct IZ IT τ υ hbc)
        (show a + bc = abc by omega) := by
  dsimp only [cohomologyClassProduct]
  rw [CohomologyClass.comp_assoc σ (CohomologyClass.liftClassOfQuasiIso IY.ι' τ)
    (CohomologyClass.liftClassOfQuasiIso IZ.ι' υ) hab hbc h,
    ← CohomologyClass.liftClassOfQuasiIso_product]

end CategoryTheory.InjectiveResolution
