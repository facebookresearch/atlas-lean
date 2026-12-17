/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntSecondFamilyDerivedComparison
public import MathlibExt.Algebra.Homology.ResolutionProductTailCoefficientPhase
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Coefficient maps on the stored CE homology resolution

The coefficient transformation maps the original horizontal homology row.
The CE row splitting earns local homology preservation, so the row map
commutes with the stored injective-resolution comparison. Applying native
cohomology identifies its action with the ordinary derived coefficient map.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uC vC uD vD

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {A : CochainComplex C ℤ} (Q : InjectiveCartanEilenbergResolutionInt A)
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

local notation "KF" => F.op.mapBicomplexInt Q.bicomplex
local notation "KG" => G.op.mapBicomplexInt Q.bicomplex

/-- The original horizontal homology row map induced by the opposite coefficient map. -/
def secondFamilyHorizontalCoefficientMap (q : ℤ) :
    KF.dualResolutionHorizontalHomologyComplex q ⟶ KG.dualResolutionHorizontalHomologyComplex q :=
  ResolutionProductTailCoefficient.horizontalHomologyMap Q.bicomplex α q

/-- Restrict the same row map to the original nonnegative injective-resolution degrees. -/
def secondFamilyNatRowCoefficientMap (q : ℤ) :
    Q.secondFamilyNatHomologyRow F q ⟶ Q.secondFamilyNatHomologyRow G q :=
  (ComplexShape.embeddingUpNat.restrictionFunctor D).map
    (secondFamilyHorizontalCoefficientMap Q α q)

@[simp]
theorem secondFamilyNatRowCoefficientMap_f (q : ℤ) (p : ℕ) :
    (secondFamilyNatRowCoefficientMap Q α q).f p =
      (homologyMap ((NatTrans.mapHomologicalComplex (NatTrans.op α) (.down ℤ)).app
        (Q.bicomplex.flip.X (p : ℤ))) q).unop := rfl

private theorem rowCoefficient_inv_naturality (r q : ℤ) :
    (Q.rowMainCoefficientHomologyIso G.op r q).inv ≫
        homologyMap ((NatTrans.mapHomologicalComplex (NatTrans.op α) (.down ℤ)).app
          (Q.bicomplex.flip.X r)) q =
      (NatTrans.op α).app ((Q.bicomplex.flip.X r).homology q) ≫
        (Q.rowMainCoefficientHomologyIso F.op r q).inv := by
  letI := (Q.rowMainSplitting r).preservesLeftHomologyOf F.op q
  letI := (Q.rowMainSplitting r).preservesRightHomologyOf F.op q
  letI := (Q.rowMainSplitting r).preservesLeftHomologyOf G.op q
  letI := (Q.rowMainSplitting r).preservesRightHomologyOf G.op q
  change (((Q.bicomplex.flip.X r).sc q).mapHomologyIso G.op).inv ≫
      ShortComplex.homologyMap (((Q.bicomplex.flip.X r).sc q).mapNatTrans (NatTrans.op α)) =
    (NatTrans.op α).app ((Q.bicomplex.flip.X r).homology q) ≫
      (((Q.bicomplex.flip.X r).sc q).mapHomologyIso F.op).inv
  rw [ShortComplex.homologyMap_mapNatTrans, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

/-- The native mapped row-homology comparison preserves arbitrary coefficient transformations. -/
@[reassoc]
theorem secondFamilyNatCoefficientRowIso_naturality (q : ℤ) :
    secondFamilyNatRowCoefficientMap Q α q ≫ (Q.secondFamilyNatCoefficientRowIso G q).hom =
      (Q.secondFamilyNatCoefficientRowIso F q).hom ≫
        (NatTrans.mapHomologicalComplex α (.up ℕ)).app (hHomologyCx Q.bicomplex q).unop := by
  apply HomologicalComplex.hom_ext
  intro p
  change (homologyMap ((NatTrans.mapHomologicalComplex (NatTrans.op α) (.down ℤ)).app
      (Q.bicomplex.flip.X (p : ℤ))) q).unop ≫
        (Q.rowMainCoefficientHomologyIso G.op (p : ℤ) q).inv.unop =
    (Q.rowMainCoefficientHomologyIso F.op (p : ℤ) q).inv.unop ≫
      ((NatTrans.op α).app ((Q.bicomplex.flip.X (p : ℤ)).homology q)).unop
  simpa only [CategoryTheory.unop_comp] using
    congrArg Quiver.Hom.unop (rowCoefficient_inv_naturality Q α (p : ℤ) q)

/-- The actual stored injective-resolution comparison intertwines the coefficient maps. -/
@[reassoc]
theorem secondFamilyNatRowInjectiveIso_naturality (q : ℤ) :
    secondFamilyNatRowCoefficientMap Q α q ≫ (Q.secondFamilyNatRowInjectiveIso G q).hom =
      (Q.secondFamilyNatRowInjectiveIso F q).hom ≫
        (NatTrans.mapHomologicalComplex α (.up ℕ)).app (Q.homologyInjectiveResolution q).cocomplex := by
  dsimp only [secondFamilyNatRowInjectiveIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, secondFamilyNatCoefficientRowIso_naturality Q α q, Category.assoc,
    ← NatTrans.mapHomologicalComplex_naturality, ← Category.assoc]

variable [HasInjectiveResolutions C]

/-- The native injective-resolution reader gives the ordinary derived coefficient action. -/
@[reassoc]
theorem secondFamilyNatRowDerived_naturality (p : ℕ) (q : ℤ) :
    homologyMap (secondFamilyNatRowCoefficientMap Q α q) p ≫
        homologyMap (Q.secondFamilyNatRowInjectiveIso G q).hom p ≫
          ((Q.homologyInjectiveResolution q).isoRightDerivedObj G p).inv =
      homologyMap (Q.secondFamilyNatRowInjectiveIso F q).hom p ≫
        ((Q.homologyInjectiveResolution q).isoRightDerivedObj F p).inv ≫
          (NatTrans.rightDerived α p).app (Opposite.unop (A.op.homology q)) := by
  rw [(Q.homologyInjectiveResolution q).rightDerived_app_eq α p]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← homologyMap_comp, secondFamilyNatRowInjectiveIso_naturality Q α q,
    homologyMap_comp, Category.assoc]

/-- The original cohomology-label transport is natural for the same ordinary coefficient map. -/
@[reassoc]
theorem secondFamilyNatRowDerivedOriginal_naturality (p : ℕ) (q : ℤ) :
    homologyMap (secondFamilyNatRowCoefficientMap Q α q) p ≫
        homologyMap (Q.secondFamilyNatRowInjectiveIso G q).hom p ≫
          ((Q.homologyInjectiveResolution q).isoRightDerivedObj G p).inv ≫
            (G.rightDerived p).map ((A.homologyOp q).unop.symm.hom) =
      homologyMap (Q.secondFamilyNatRowInjectiveIso F q).hom p ≫
        ((Q.homologyInjectiveResolution q).isoRightDerivedObj F p).inv ≫
          (F.rightDerived p).map ((A.homologyOp q).unop.symm.hom) ≫
            (NatTrans.rightDerived α p).app (A.homology q) := by
  simp only [Category.assoc]
  rw [secondFamilyNatRowDerived_naturality_assoc Q α p q,
    ← (NatTrans.rightDerived α p).naturality ((A.homologyOp q).unop.symm.hom)]

end CochainComplex.InjectiveCartanEilenbergResolutionInt
