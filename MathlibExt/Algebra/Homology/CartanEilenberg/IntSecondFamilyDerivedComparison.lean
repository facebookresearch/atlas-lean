/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntFirstPageRow
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntMainRowSplitting
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntComparison
public import MathlibExt.Algebra.Homology.Embedding.NonnegativeIntNatCohomology
public import MathlibExt.CategoryTheory.Abelian.Injective.OpDuality
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Ordinary second-family terms of an integer CE coresolution

The actual horizontal row splittings of a supplied Cartan–Eilenberg
coresolution identify its mapped row homology with the coefficient image of
its stored homology resolution. Their naturality gives an isomorphism of
the whole nonnegative resolution complex.

The same native second page is therefore `RᵖF(HᑫA)`. The nonnegative
resolution is the one stored in the supplied CE data; negative resolution
degrees vanish. The native integer phase is retained before untwisting, and
the degree-zero comparison uses the actual injective-resolution unit.
No source total, total augmentation quasi-isomorphism or total injectivity
is needed for this computation.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uC vC uD vD

namespace CochainComplex

variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- The native phase untwisting is the identity in resolution degree zero. -/
@[simp]
theorem verticalIntegerSignTwistIso_hom_f_zero
    (K : CochainComplex D ℤ) (q : ℤ) :
    (K.verticalIntegerSignTwistIso q).hom.f 0 = 𝟙 (K.X 0) := by
  change (0 * q).negOnePow • 𝟙 (K.X 0) = 𝟙 (K.X 0)
  simp

/-- Its inverse has the same genuine degree-zero coordinate. -/
@[simp]
theorem verticalIntegerSignTwistIso_inv_f_zero
    (K : CochainComplex D ℤ) (q : ℤ) :
    (K.verticalIntegerSignTwistIso q).inv.f 0 = 𝟙 (K.X 0) := by
  change (0 * q).negOnePow • 𝟙 (K.X 0) = 𝟙 (K.X 0)
  simp

end CochainComplex

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {A : ChainComplex Cᵒᵖ ℤ} (Q : CartanEilenbergResolutionInt A)

@[simp]
theorem homologyInjectiveResolution_cocomplex (q : ℤ) :
    (Q.homologyInjectiveResolution q).cocomplex =
      (Q.homologyResolution q).complex.unop := rfl

/-- The unit is the unop of the same stored projective-resolution
augmentation in degree zero. -/
@[simp]
theorem homologyInjectiveResolution_ι_f_zero (q : ℤ) :
    (Q.homologyInjectiveResolution q).ι.f 0 =
      ((Q.homologyResolution q).π.f 0).unop := by
  change (single₀UnopIso (Opposite.unop (A.homology q))).hom.f 0 ≫
    ((Q.homologyResolution q).π.f 0).unop = _
  rw [single₀UnopIso_hom_f_zero, Category.id_comp]

/-- The raw homology row and the same native injective resolution are
identified by the actual equality of complexes in the CE data. -/
def homologyResolutionUnopComplexIso (q : ℤ) :
    (HomologicalComplex₂.hHomologyCx Q.bicomplex q).unop ≅
      (Q.homologyInjectiveResolution q).cocomplex :=
  eqToIso (by
    change (HomologicalComplex₂.hHomologyCx Q.bicomplex q).unop =
      (Q.homologyResolution q).complex.unop
    rw [Q.homologyResolution_complex])

end CategoryTheory.CartanEilenbergResolutionInt

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {A : CochainComplex C ℤ} (Q : InjectiveCartanEilenbergResolutionInt A)

variable (F : C ⥤ D) [F.Additive]

private abbrev M := F.op.mapBicomplexInt Q.bicomplex

/-- Restrict the actual mapped horizontal-homology row to nonnegative
resolution degrees. The original homology degree remains an integer. -/
def secondFamilyNatHomologyRow (q : ℤ) : CochainComplex D ℕ :=
  (ComplexShape.embeddingUpNat.restrictionFunctor D).obj
    ((F.op.mapBicomplexInt Q.bicomplex).dualResolutionHorizontalHomologyComplex q)

/-- The actual coefficient row charts are natural for the original vertical
row maps; consequently they identify the whole native resolution complex. -/
def secondFamilyNatCoefficientRowIso (q : ℤ) :
    Q.secondFamilyNatHomologyRow F q ≅
      (F.mapHomologicalComplex (.up ℕ)).obj
        (HomologicalComplex₂.hHomologyCx Q.bicomplex q).unop :=
  HomologicalComplex.isoOfComponents
    (fun p => (Q.rowMainCoefficientHomologyIso F.op (p : ℤ) q).unop.symm)
    (fun p p' hp => by
      obtain rfl : p + 1 = p' := hp
      let a := Q.bicomplex.flip.d ((p + 1 : ℕ) : ℤ) (p : ℤ)
      let e := Q.rowMainCoefficientHomologyIso F.op (p : ℤ) q
      let e' := Q.rowMainCoefficientHomologyIso F.op ((p + 1 : ℕ) : ℤ) q
      have hn := Q.rowMainCoefficientHomologyIso_naturality
        F.op ((p + 1 : ℕ) : ℤ) (p : ℤ) q
      change homologyMap ((F.op.mapHomologicalComplex (.down ℤ)).map a) q ≫ e.hom =
        e'.hom ≫ F.op.map (homologyMap a q) at hn
      have hi :
          e'.inv ≫ homologyMap ((F.op.mapHomologicalComplex (.down ℤ)).map a) q =
            F.op.map (homologyMap a q) ≫ e.inv := by
        apply (cancel_mono e.hom).1
        rw [Category.assoc, hn, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
          Category.assoc, Iso.inv_hom_id, Category.comp_id]
      change e.inv.unop ≫ (F.op.map (homologyMap a q)).unop =
        (homologyMap ((F.op.mapHomologicalComplex (.down ℤ)).map a) q).unop ≫ e'.inv.unop
      simpa only [CategoryTheory.unop_comp] using (congrArg Quiver.Hom.unop hi).symm)

/-- The same coefficient charts compute cohomology using the native
injective resolution selected from the stored homology-resolution data. -/
def secondFamilyNatRowInjectiveIso (q : ℤ) :
    Q.secondFamilyNatHomologyRow F q ≅
      (F.mapHomologicalComplex (.up ℕ)).obj
        (Q.homologyInjectiveResolution q).cocomplex :=
  Q.secondFamilyNatCoefficientRowIso F q ≪≫
    (F.mapHomologicalComplex (.up ℕ)).mapIso (Q.homologyResolutionUnopComplexIso q)

/-- The mapped row is zero at every negative resolution degree, by the
given CE vanishing field, without an original-complex bound. -/
theorem secondFamilyHomologyRow_isZero_neg (p q : ℤ) (hp : p < 0) :
    IsZero (((F.op.mapBicomplexInt Q.bicomplex).dualResolutionHorizontalHomologyComplex q).X p) := by
  let K := ((F.op.mapBicomplexInt Q.bicomplex).flip.X p).unop
  have hz : IsZero (K.X q) := by
    change IsZero (Opposite.unop (F.op.obj ((Q.bicomplex.X q).X p)))
    exact (F.op.map_isZero (Q.vanishes q p hp)).unop
  exact (ShortComplex.isZero_homology_of_isZero_X₂ (K.sc q) hz).of_iso
    ((F.op.mapBicomplexInt Q.bicomplex).dualResolutionRowHomologyTermIso p q).symm

instance secondFamilyHomologyRow_supported (q : ℤ) :
    ((F.op.mapBicomplexInt Q.bicomplex).dualResolutionHorizontalHomologyComplex q).IsStrictlySupported
      ComplexShape.embeddingUpNat :=
  isStrictlySupported_embeddingUpNat_of_negative_zero _
    (fun p hp => Q.secondFamilyHomologyRow_isZero_neg F p q hp)

variable [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]

/-- The original signed first-page row, restricted to its genuine
nonnegative support, computes the same stored injective resolution. -/
def secondFamilyPageOneRowNatIso (q : ℤ) :
    (ComplexShape.embeddingUpNat.restrictionFunctor D).obj
        ((F.op.mapBicomplexInt Q.bicomplex).dualResolutionTailSpectralSequence.firstPageRow q) ≅
      (F.mapHomologicalComplex (.up ℕ)).obj
        (Q.homologyInjectiveResolution q).cocomplex :=
  (ComplexShape.embeddingUpNat.restrictionFunctor D).mapIso
      ((F.op.mapBicomplexInt Q.bicomplex).dualResolutionTailFirstPageRowUntwistedIso q) ≪≫
    Q.secondFamilyNatRowInjectiveIso F q

/-- The actual second page vanishes in every negative resolution degree. -/
theorem secondFamilyPageTwo_isZero_neg (p q : ℤ) (hp : p < 0) :
    IsZero ((((F.op.mapBicomplexInt Q.bicomplex).dualResolutionTailSpectralSequence).page 2).X (p, q)) :=
  (ShortComplex.isZero_homology_of_isZero_X₂
    (((F.op.mapBicomplexInt Q.bicomplex).dualResolutionHorizontalHomologyComplex q).sc p)
    (Q.secondFamilyHomologyRow_isZero_neg F p q hp)).of_iso
      ((F.op.mapBicomplexInt Q.bicomplex).dualResolutionTailE2HomologyResolutionIso p q)

section OrdinaryRightDerived

variable [HasInjectiveResolutions C]

/-- The native phase-normalized second page is the ordinary derived functor
on the original cohomology object, in every nonnegative resolution degree. -/
def secondFamilyPageTwoDerivedIso (p : ℕ) (q : ℤ) :
    (((F.op.mapBicomplexInt Q.bicomplex).dualResolutionTailSpectralSequence).page 2).X ((p : ℤ), q) ≅
      (F.rightDerived p).obj (A.homology q) :=
  (F.op.mapBicomplexInt Q.bicomplex).dualResolutionTailE2HomologyResolutionIso (p : ℤ) q ≪≫
    ((F.op.mapBicomplexInt Q.bicomplex).dualResolutionHorizontalHomologyComplex q).nonnegativeIntNatHomologyIso p ≪≫
    (HomologicalComplex.homologyFunctor D (.up ℕ) p).mapIso
      (Q.secondFamilyNatRowInjectiveIso F q) ≪≫
    ((Q.homologyInjectiveResolution q).isoRightDerivedObj F p).symm ≪≫
    (F.rightDerived p).mapIso ((A.homologyOp q).unop.symm)

/-- The all-integer second-family display, with the original natural-number
derived functor in nonnegative degree and zero in negative degree. -/
def secondFamilyPageTwoAllIntIso (p q : ℤ) :
    (((F.op.mapBicomplexInt Q.bicomplex).dualResolutionTailSpectralSequence).page 2).X (p, q) ≅
      (match p with
      | Int.ofNat n => (F.rightDerived n).obj (A.homology q)
      | Int.negSucc _ => (0 : D)) := by
  cases p with
  | ofNat p => exact Q.secondFamilyPageTwoDerivedIso F p q
  | negSucc p =>
      exact (Q.secondFamilyPageTwo_isZero_neg F (Int.negSucc p) q (by omega)).isoZero

/-- The degree-zero computation is induced by the same native
injective-resolution unit selected from the stored CE augmentation. -/
theorem secondFamilyNativeUnitToHomology (q : ℤ) :
    F.toRightDerivedZero.app (Opposite.unop (A.op.homology q)) ≫
        ((Q.homologyInjectiveResolution q).isoRightDerivedObj F 0).hom =
      (Q.homologyInjectiveResolution q).toRightDerivedZero' F ≫
        (CochainComplex.isoHomologyπ₀
          ((F.mapHomologicalComplex (.up ℕ)).obj
            (Q.homologyInjectiveResolution q).cocomplex)).hom := by
  rw [(Q.homologyInjectiveResolution q).toRightDerivedZero_eq F]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable [PreservesFiniteLimits F]

/-- In degree zero the native second page is the actual coefficient image
of the original cohomology object, through the canonical ordinary unit. -/
def secondFamilyPageTwoZeroCoefficientIso (q : ℤ) :
    (((F.op.mapBicomplexInt Q.bicomplex).dualResolutionTailSpectralSequence).page 2).X (0, q) ≅
      F.obj (A.homology q) :=
  Q.secondFamilyPageTwoDerivedIso F 0 q ≪≫
    F.rightDerivedZeroIsoSelf.app (A.homology q)

end OrdinaryRightDerived

end CochainComplex.InjectiveCartanEilenbergResolutionInt
