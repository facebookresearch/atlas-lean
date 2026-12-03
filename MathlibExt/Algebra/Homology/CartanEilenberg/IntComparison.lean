/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua, Avocado
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntModels
public import MathlibExt.CategoryTheory.Abelian.Injective.OpDuality

/-!
# Actual row-resolution maps of integer Cartan--Eilenberg models

An actual bicomplex map induces a map on the native horizontal homology
complex. Restricting its resolution index to the naturals and transporting
through the stored resolution-complex equalities gives a map of the selected
projective resolutions. The augmentation square is earned from the original
row-zero square and the recorded homology-augmentation ties.

The native opposite-resolution API then gives an actual map of injective
resolutions. The inputs are the actual maps and their augmentation square;
no derived comparison isomorphism or spectral-page equality is a premise.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A B E : ChainComplex C ℤ}

private theorem eqToHom_comp_cast {K L Y : ChainComplex C ℕ}
    (h : K = L) (f : K ⟶ Y) : eqToHom h ≫ (h ▸ f) = f := by
  cases h
  exact Category.id_comp f

private theorem eqToHom_symm_comp_cast {K L Y : ChainComplex C ℕ}
    (h : K = L) (f : K ⟶ Y) : eqToHom h.symm ≫ f = h ▸ f := by
  cases h
  exact Category.id_comp f

/-- Restrict the actual flipped homology-complex map to nonnegative
resolution degrees. -/
def homologyComplexMap (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (w : P.bicomplex ⟶ Q.bicomplex) (q : ℤ) :
    hHomologyCx P.bicomplex q ⟶ hHomologyCx Q.bicomplex q :=
  (ComplexShape.embeddingDownNatToInt.restrictionFunctor C).map
    (verticalHomologyComplexMapOfShapes
      ((flipFunctor C (ComplexShape.down ℤ) (ComplexShape.down ℤ)).map w) q)

@[simp]
theorem homologyComplexMap_f (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (w : P.bicomplex ⟶ Q.bicomplex)
    (q : ℤ) (n : ℕ) :
    (P.homologyComplexMap Q w q).f n =
      homologyMap (((flipFunctor C (ComplexShape.down ℤ)
        (ComplexShape.down ℤ)).map w).f (n : ℤ)) q := rfl

@[simp]
theorem homologyComplexMap_f_zero (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (w : P.bicomplex ⟶ Q.bicomplex) (q : ℤ) :
    (P.homologyComplexMap Q w q).f 0 = homologyMap (colZeroMap w) q := rfl

@[simp]
theorem homologyComplexMap_id (P : CartanEilenbergResolutionInt A) (q : ℤ) :
    P.homologyComplexMap P (𝟙 P.bicomplex) q = 𝟙 _ := by
  simp [homologyComplexMap]

@[reassoc]
theorem homologyComplexMap_comp (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (R : CartanEilenbergResolutionInt E)
    (w : P.bicomplex ⟶ Q.bicomplex) (v : Q.bicomplex ⟶ R.bicomplex) (q : ℤ) :
    P.homologyComplexMap R (w ≫ v) q =
      P.homologyComplexMap Q w q ≫ Q.homologyComplexMap R v q := by
  simp [homologyComplexMap, verticalHomologyComplexMapOfShapes_comp]

/-- The original augmentation square gives the actual homology-row
augmentation square, through the degree-zero ties. -/
@[reassoc]
theorem homologyComplexMap_comp_aug (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (f : A ⟶ B)
    (w : P.bicomplex ⟶ Q.bicomplex)
    (hw : colZeroMap w ≫ Q.aug = P.aug ≫ f) (q : ℤ) :
    P.homologyComplexMap Q w q ≫ Q.homologyAug q =
      P.homologyAug q ≫ (ChainComplex.single₀ C).map (homologyMap f q) := by
  apply (ChainComplex.toSingle₀Equiv (hHomologyCx P.bicomplex q) (B.homology q)).injective
  apply Subtype.ext
  change (P.homologyComplexMap Q w q).f 0 ≫ (Q.homologyAug q).f 0 =
    (P.homologyAug q).f 0 ≫ ((ChainComplex.single₀ C).map (homologyMap f q)).f 0
  rw [P.homologyComplexMap_f_zero, Q.homology_aug_zero, P.homology_aug_zero,
    ChainComplex.single₀_map_f_zero]
  have h := congrArg (fun g : (P.bicomplex.flip).X 0 ⟶ B => homologyMap g q) hw
  simpa only [homologyMap_comp] using h

/-- The actual equality of the resolution complex transports its actual
augmentation to the supplied homology augmentation. -/
@[reassoc]
theorem homologyResolution_transport_π (P : CartanEilenbergResolutionInt A) (q : ℤ) :
    eqToHom (P.homologyResolution_complex q).symm ≫ (P.homologyResolution q).π =
      P.homologyAug q := by
  rw [eqToHom_symm_comp_cast, P.homologyResolution_π]

@[reassoc]
theorem homologyResolution_from_aug (P : CartanEilenbergResolutionInt A) (q : ℤ) :
    eqToHom (P.homologyResolution_complex q) ≫ P.homologyAug q =
      (P.homologyResolution q).π := by
  rw [← P.homologyResolution_π]
  exact eqToHom_comp_cast _ _

/-- Conjugate the actual Nat homology-complex map by the stored actual
resolution-complex equalities. -/
def homologyResolutionMap (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (w : P.bicomplex ⟶ Q.bicomplex) (q : ℤ) :
    (P.homologyResolution q).complex ⟶ (Q.homologyResolution q).complex :=
  eqToHom (P.homologyResolution_complex q) ≫ P.homologyComplexMap Q w q ≫
    eqToHom (Q.homologyResolution_complex q).symm

/-- Its augmentation compatibility is derived from the original row square. -/
@[reassoc]
theorem homologyResolutionMap_comp_π (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (f : A ⟶ B)
    (w : P.bicomplex ⟶ Q.bicomplex)
    (hw : colZeroMap w ≫ Q.aug = P.aug ≫ f) (q : ℤ) :
    P.homologyResolutionMap Q w q ≫ (Q.homologyResolution q).π =
      (P.homologyResolution q).π ≫ (ChainComplex.single₀ C).map (homologyMap f q) := by
  unfold homologyResolutionMap
  simp only [Category.assoc]
  rw [Q.homologyResolution_transport_π, P.homologyComplexMap_comp_aug Q f w hw q]
  rw [← Category.assoc, P.homologyResolution_from_aug]

/-- The actual row map is a native projective-resolution morphism over
the original homology map. -/
def homologyResolutionHom (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (f : A ⟶ B)
    (w : P.bicomplex ⟶ Q.bicomplex)
    (hw : colZeroMap w ≫ Q.aug = P.aug ≫ f) (q : ℤ) :
    ProjectiveResolution.Hom (P.homologyResolution q) (Q.homologyResolution q)
      (homologyMap f q) where
  hom := P.homologyResolutionMap Q w q
  hom_f_zero_comp_π_f_zero := by
    have h := HomologicalComplex.congr_hom (P.homologyResolutionMap_comp_π Q f w hw q) 0
    simpa only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero] using h

@[simp]
theorem homologyResolutionHom_hom (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (f : A ⟶ B)
    (w : P.bicomplex ⟶ Q.bicomplex)
    (hw : colZeroMap w ≫ Q.aug = P.aug ≫ f) (q : ℤ) :
    (P.homologyResolutionHom Q f w hw q).hom = P.homologyResolutionMap Q w q := rfl

section Opposite

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A B : ChainComplex Cᵒᵖ ℤ}

/-- The native unop resolution of the actual selected projective homology row. -/
def homologyInjectiveResolution (P : CartanEilenbergResolutionInt A) (q : ℤ) :
    InjectiveResolution (Opposite.unop (A.homology q)) :=
  projectiveResolutionUnopInj (P.homologyResolution q)

/-- Dualize the earned native projective-resolution map to an actual native
injective-resolution morphism, with its actual augmentation square. -/
def homologyInjectiveResolutionHom (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (f : A ⟶ B)
    (w : P.bicomplex ⟶ Q.bicomplex)
    (hw : colZeroMap w ≫ Q.aug = P.aug ≫ f) (q : ℤ) :
    InjectiveResolution.Hom (Q.homologyInjectiveResolution q)
      (P.homologyInjectiveResolution q) (homologyMap f q).unop where
  hom := (HomologicalComplex.unopFunctor C (ComplexShape.down ℕ)).map
    (P.homologyResolutionMap Q w q).op
  ι_f_zero_comp_hom_f_zero := by
    let φ := P.homologyResolutionHom Q f w hw q
    have h := φ.hom_f_zero_comp_π_f_zero
    rw [ChainComplex.single₀_map_f_zero] at h
    have h' := congrArg (fun g : (P.homologyResolution q).complex.X 0 ⟶ B.homology q =>
      g.unop) h
    change ((single₀UnopIso (Opposite.unop (B.homology q))).hom.f 0 ≫
        ((Q.homologyResolution q).π.f 0).unop) ≫
        ((P.homologyResolutionMap Q w q).f 0).unop =
      ((CochainComplex.single₀ C).map (homologyMap f q).unop).f 0 ≫
        ((single₀UnopIso (Opposite.unop (A.homology q))).hom.f 0 ≫
          ((P.homologyResolution q).π.f 0).unop)
    rw [single₀UnopIso_hom_f_zero, single₀UnopIso_hom_f_zero,
      Category.id_comp, Category.id_comp, CochainComplex.single₀_map_f_zero]
    simpa only [unop_comp, homologyResolutionHom_hom] using h'

end Opposite

end CategoryTheory.CartanEilenbergResolutionInt
