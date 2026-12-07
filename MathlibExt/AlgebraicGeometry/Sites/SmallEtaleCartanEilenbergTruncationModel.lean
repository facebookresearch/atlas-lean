/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleCartanEilenbergModelComparison

/-!
# A Cartan–Eilenberg model of the actual smart lower truncation

If `K.IsGE b`, its actual smart truncation is termwise bounded below and
the original projection is a quasi-isomorphism. A chosen CE resolution of
that specific truncated complex therefore gives a bounded injective total.
Its mapped total computes the same canonical `RΓ K`; the augmentation from
`K` is the original projection followed by the original CE augmentation.

Naturality retains the actual truncation map at a common true lower cut
and a certified CE lift of that map. The CE data in this construction belong
to `K.truncGE b`, rather than to an arbitrary untruncated representative.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u w vR vAb

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open CochainComplex.InjectiveCartanEilenbergResolutionInt

namespace AlgebraicGeometry.Scheme.DerivedSections

variable (X : Scheme.{u})

local notation "Ab" => AddCommGrpCat.{max u w}
local notation "Sh" => Sheaf X.smallEtaleTopology Ab
local notation "Γ" => Sheaf.Γ X.smallEtaleTopology Ab
local notation "Γc" => Γ.mapHomologicalComplex (.up ℤ)
local notation "qSh" => HomotopyCategory.quotient Sh (.up ℤ)
local notation "qAb" => HomotopyCategory.quotient Ab (.up ℤ)
local notation "QhSh" => (DerivedCategory.Qh : HomotopyCategory Sh (.up ℤ) ⥤ DerivedCategory Sh)
local notation "QhAb" => (DerivedCategory.Qh : HomotopyCategory Ab (.up ℤ) ⥤ DerivedCategory Ab)
local notation "RΓ" => HomotopyCategory.KInjectiveResolution.totalRightDerived Sh
  (Γ.mapHomotopyCategory (.up ℤ) ⋙ QhAb)
local notation "ηΓ" => HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit Sh
  (Γ.mapHomotopyCategory (.up ℤ) ⋙ QhAb)

variable [HasDerivedCategory.{vR} Sh] [HasDerivedCategory.{vAb} Ab]
  {K L : CochainComplex Sh ℤ}

private theorem canonicalSectionsComplexUnit_naturality (f : K ⟶ L) :
    DerivedCategory.Q.map (Γc.map f) ≫ smallEtaleCanonicalTotalComplexUnit.{u, w} X L =
      smallEtaleCanonicalTotalComplexUnit.{u, w} X K ≫ RΓ.map (DerivedCategory.Q.map f) := by
  have hc := (DerivedCategory.quotientCompQhIso Ab).inv.naturality (Γc.map f)
  have hs := (DerivedCategory.quotientCompQhIso Sh).hom.naturality f
  have hη := ηΓ.naturality (qSh.map f)
  dsimp only [smallEtaleCanonicalTotalComplexUnit, Functor.canonicalTotalRightDerivedComplexUnit]
  rw [← Category.assoc, hc, Category.assoc, hη, Category.assoc,
    ← RΓ.map_comp, hs, RΓ.map_comp]
  simp only [Category.assoc]

/-- The original smart projection followed by the original CE product augmentation. -/
def smallEtaleTruncationCEAugmentation
    (K : CochainComplex Sh ℤ) (b : ℤ)
    (Q : CochainComplex.InjectiveCartanEilenbergResolutionInt (K.truncGE b))
    [Q.bicomplex.HasTotal (.down ℤ)] : K ⟶ Q.productTotalComplex :=
  K.πTruncGE b ≫ Q.productTotalAugmentation

/-- The actual coefficient augmentation starts from termwise sections of `K`. -/
def smallEtaleTruncationCECoefficientAugmentation
    (K : CochainComplex Sh ℤ) (b : ℤ)
    (Q : CochainComplex.InjectiveCartanEilenbergResolutionInt (K.truncGE b))
    [(Γ.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)] :
    Γc.obj K ⟶ Γ.rightMappedTotalInt (K.truncGE b) Q :=
  Γc.map (K.πTruncGE b) ≫ Q.mappedProductTotalAugmentation Γ

/-- The quasi-isomorphism is earned from `K.IsGE b` and the actual CE data
on the actual strictly supported smart truncation. -/
theorem smallEtaleTruncationCEAugmentation_quasiIso
    (K : CochainComplex Sh ℤ) (b : ℤ) [K.IsGE b]
    (Q : CochainComplex.InjectiveCartanEilenbergResolutionInt (K.truncGE b))
    [Q.bicomplex.HasTotal (.down ℤ)] : QuasiIso (smallEtaleTruncationCEAugmentation X K b Q) := by
  letI : QuasiIso Q.productTotalAugmentation :=
    Q.quasiIso_productTotalAugmentation_of_termwise_bound b
      (fun p hp => (K.truncGE b).isZero_of_isStrictlyGE b p hp)
  dsimp only [smallEtaleTruncationCEAugmentation]
  infer_instance

/-- The actual mapped CE total of the smart truncation computes canonical
derived sections of the original cohomologically bounded input. -/
def smallEtaleTruncationCECanonicalDerivedIso
    (K : CochainComplex Sh ℤ) (b : ℤ) [K.IsGE b]
    (Q : CochainComplex.InjectiveCartanEilenbergResolutionInt (K.truncGE b))
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(Γ.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)] :
    DerivedCategory.Q.obj (Γ.rightMappedTotalInt (K.truncGE b) Q) ≅
      RΓ.obj (DerivedCategory.Q.obj K) :=
  smallEtaleCECanonicalDerivedIso.{u, w} X Q b ≪≫
    (RΓ.mapIso (asIso (DerivedCategory.Q.map (K.πTruncGE b)))).symm

/-- The projection/CE augmentation composite is the literal canonical
sections unit on the original complex. -/
@[reassoc]
theorem smallEtaleTruncationCECanonicalDerivedIso_unit
    (K : CochainComplex Sh ℤ) (b : ℤ) [K.IsGE b]
    (Q : CochainComplex.InjectiveCartanEilenbergResolutionInt (K.truncGE b))
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(Γ.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)] :
    DerivedCategory.Q.map (smallEtaleTruncationCECoefficientAugmentation X K b Q) ≫
        (smallEtaleTruncationCECanonicalDerivedIso.{u, w} X K b Q).hom =
      smallEtaleCanonicalTotalComplexUnit.{u, w} X K := by
  dsimp only [smallEtaleTruncationCECoefficientAugmentation,
    smallEtaleTruncationCECanonicalDerivedIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_inv]
  rw [Functor.map_comp, Category.assoc, ← Category.assoc,
    smallEtaleCECanonicalDerivedIso_unit,
    canonicalSectionsComplexUnit_naturality, Category.assoc]
  simp only [Functor.mapIso_hom, ← RΓ.map_comp, Iso.hom_inv_id,
    Functor.map_id, Category.comp_id]

/-- At a common true lower cut, the actual truncation map and its certified
CE lift give the actual canonical derived restriction in the complex variable. -/
@[reassoc]
theorem smallEtaleTruncationCECanonicalDerivedIso_naturality
    (f : K ⟶ L) (b : ℤ) [K.IsGE b] [L.IsGE b]
    (P : CochainComplex.InjectiveCartanEilenbergResolutionInt (K.truncGE b))
    (Q : CochainComplex.InjectiveCartanEilenbergResolutionInt (L.truncGE b))
    [P.bicomplex.HasTotal (.down ℤ)] [Q.bicomplex.HasTotal (.down ℤ)]
    [(Γ.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]
    [(Γ.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (w : Q.bicomplex ⟶ P.bicomplex)
    (hw : colZeroMap w ≫ P.aug = Q.aug ≫
      (HomologicalComplex.opFunctor Sh (.up ℤ)).map (CochainComplex.truncGEMap f b).op) :
    DerivedCategory.Q.map (mappedProductTotalComplexMap Γ P Q w) ≫
        (smallEtaleTruncationCECanonicalDerivedIso.{u, w} X L b Q).hom =
      (smallEtaleTruncationCECanonicalDerivedIso.{u, w} X K b P).hom ≫
        RΓ.map (DerivedCategory.Q.map f) := by
  let eK := asIso (DerivedCategory.Q.map (K.πTruncGE b))
  let eL := asIso (DerivedCategory.Q.map (L.πTruncGE b))
  have hπ : eK.hom ≫ DerivedCategory.Q.map (CochainComplex.truncGEMap f b) =
      DerivedCategory.Q.map f ≫ eL.hom := by
    simpa only [eK, eL, asIso_hom, Functor.map_comp] using
      congrArg DerivedCategory.Q.map (CochainComplex.πTruncGE_naturality f b)
  have hInv : DerivedCategory.Q.map (CochainComplex.truncGEMap f b) ≫ eL.inv =
      eK.inv ≫ DerivedCategory.Q.map f := by
    apply (cancel_epi eK.hom).1
    rw [← Category.assoc, hπ, Category.assoc, eL.hom_inv_id, Category.comp_id,
      ← Category.assoc, eK.hom_inv_id, Category.id_comp]
  dsimp only [smallEtaleTruncationCECanonicalDerivedIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_inv]
  rw [← Category.assoc, smallEtaleCECanonicalDerivedIso_naturality
    X P Q (CochainComplex.truncGEMap f b) w hw b b, Category.assoc,
    ← RΓ.map_comp, hInv, RΓ.map_comp]
  simp only [Category.assoc]

end AlgebraicGeometry.Scheme.DerivedSections
