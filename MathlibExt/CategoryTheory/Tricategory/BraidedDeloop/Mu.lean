/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Tricategory.BraidedDeloop.Data
import MathlibExt.CategoryTheory.Bicategory.Adjunction.Mate.HComp
import MathlibExt.CategoryTheory.Tricategory.Duality.Op.Comp

/-!
# Braided delooping `Mu` unitor component

For an ordinary braided monoidal category `C`, this module provides the single
public component isomorphism required for `TricategoryCells.unitor`:
`Mu.unitor` with exact `unitSrc`/`𝟙 (f ≫ g)` endpoints. Orientation is read from
pinned `Tricategory.Basic`. The construction uses `BraidedDeloop.Data`
and uses the public `unitSrc_eq` projection at the canonical inferred instance,
reducing to the genuine monoidal coherence isomorphism, while preserving the
braiding-bearing tensorator.

Naturality `Mu.unitor_naturality` matches the generic
`TricategoryCells.unitor_naturality` field at the canonical `BraidedDeloop C`
instance, via the public whole-Iso `HEq` bridges and the six naturality
endpoint projections.

The public characteristic API crossing the sealed construction boundary is
`unitor_iso_heq` / `unitor_hom_heq` collapsing to the ambient
`CategoryTheory.monoidalIso S (𝟙_ C)` where `S` is the public `unitSrc_eq`
tensor word `(𝟙 ⊗ 𝟙) ⊗ (𝟙 ⊗ (𝟙 ⊗ 𝟙))`, in Iso and hom-projection forms for
downstream unit-axiom transport without unfolding the construction.
Orientation follows `unitSrc`/`𝟙 (f ≫ g)`.

Nonclaim: no `Lambda`/`Rho`, no pentagonator, no `TricategoryCells` instance,
no final axioms, and no `Tricategory` instance appear here. Those remain for
later layers. This module adds no instance, wrapper alias, or unrelated
helper.
-/

@[expose] public section

namespace CategoryTheory
namespace BraidedDeloop
namespace Mu

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory.{v} C]

open Category MonoidalCategory TricategoryStruct TricategoryData

/-- Unitor comparison with exact `unitSrc`/`𝟙 (f ≫ g)` endpoints. -/
def unitor {a b c : BraidedDeloop C} (f : a ⟶ b) (g : b ⟶ c) :
    TricategoryData.unitSrc (B := BraidedDeloop C) f g ≅ 𝟙 (f ≫ g) := by
  have hSrc : TricategoryData.unitSrc (B := BraidedDeloop C) f g =
      (((𝟙_ C : C) ⊗ (𝟙_ C : C)) ⊗
        ((𝟙_ C : C) ⊗ ((𝟙_ C : C) ⊗ (𝟙_ C : C)))) :=
    BraidedDeloop.unitSrc_eq C a b c f g
  have hTgt : (𝟙 (f ≫ g)) = (𝟙_ C : C) := rfl
  exact eqToIso hSrc ≪≫ CategoryTheory.monoidalIso _ _ ≪≫ (eqToIso hTgt).symm

/-- Public whole-Iso bridge for the `Mu` unitor at arbitrary 1-cells.

Orientation: from `Mu.unitor C f g` to the collapsed ambient
`CategoryTheory.monoidalIso S (𝟙_ C)` where `S` is the public `unitSrc_eq`
tensor word `((𝟙_ C ⊗ 𝟙_ C) ⊗ (𝟙_ C ⊗ (𝟙_ C ⊗ 𝟙_ C)))`.

Purpose: reusable cross-module component bridge so downstream unit axioms can
consume `Mu.unitor` without unfolding its construction; covers all `a b c f g`
with one API and no thin wrapper.

Nonclaims: provides no hom corollary beyond `unitor_hom_heq`, changes no
`unitor_naturality` proof, adds no unit-axiom assembly, and exposes nothing
about the definition body beyond this whole-Iso `HEq`. -/
public theorem unitor_iso_heq {a b c : BraidedDeloop C} (f : a ⟶ b) (g : b ⟶ c) :
    HEq (unitor C f g)
      (CategoryTheory.monoidalIso
        (((𝟙_ C : C) ⊗ (𝟙_ C : C)) ⊗
          ((𝟙_ C : C) ⊗ ((𝟙_ C : C) ⊗ (𝟙_ C : C)))) (𝟙_ C : C)) := by
  have hSrc := BraidedDeloop.unitSrc_eq C a b c f g
  have hTgt : (𝟙 (f ≫ g)) = (𝟙_ C : C) := rfl
  exact heq_eqToIso_sandwich hSrc _ hTgt.symm

/-- Hom projection of the `Mu` unitor collapse, for direct use in
`heq_whiskerLeft_comp` / `heq_comp_whiskerRight` without unfolding sealed code.
Same collapsed endpoints and orientation as `unitor_iso_heq`. Nonclaim: no
`Cells` instance, no pentagonator, no final `Tricategory` instance. -/
public theorem unitor_hom_heq {a b c : BraidedDeloop C} (f : a ⟶ b) (g : b ⟶ c) :
    HEq (unitor C f g).hom
      ((CategoryTheory.monoidalIso
        (((𝟙_ C : C) ⊗ (𝟙_ C : C)) ⊗
          ((𝟙_ C : C) ⊗ ((𝟙_ C : C) ⊗ (𝟙_ C : C)))) (𝟙_ C : C)).hom) := by
  have hSrc := BraidedDeloop.unitSrc_eq C a b c f g
  have hTgt : (𝟙 (f ≫ g)) = (𝟙_ C : C) := rfl
  exact heq_iso_hom hSrc hTgt (unitor_iso_heq C f g)

private theorem compMapComp_eq_middleFour {a b c : BraidedDeloop C}
    {X Y Z : (a ⟶ b) × (b ⟶ c)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (TricategoryStruct.comp' (B := BraidedDeloop C)).mapComp f g =
      CategoryTheory.middleFourIso C f.1 g.1 f.2 g.2 := by
  apply Iso.ext
  exact CategoryTheory.braidedComp_mapComp_hom_explicit C f g

/-- `comp'.map` directly to tensor, avoiding the `braidedComp` intermediate. -/
private theorem compMap_eq_tensor {a b c : BraidedDeloop C}
    {X Y : (a ⟶ b) × (b ⟶ c)} (p : X ⟶ Y) :
    (TricategoryStruct.comp' (B := BraidedDeloop C)).map p = p.1 ⊗ p.2 :=
  rfl

/-- `comp'.map₂Iso` directly to the tensor-hom Iso, avoiding the
`braidedComp.map₂Iso` intermediate whose implicit type args mismatch under
`implicit` transparency. Hom and inv are definitionally the tensor of the two
component homs and invs. -/
private theorem compMap₂Iso_eq_tensor {a b c : BraidedDeloop C}
    {X Y : (a ⟶ b) × (b ⟶ c)} {p q : X ⟶ Y} (I : p ≅ q) :
    (TricategoryStruct.comp' (B := BraidedDeloop C)).map₂Iso I =
      (MonoidalCategory.tensor C).mapIso I :=
  rfl

private theorem unitSrcNat_hcomp_private {B : Type*}
    [TricategoryData B] {a b c : B}
    {f f' : a ⟶ b} {g g' : b ⟶ c} (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    TricategoryData.unitSrcNat (B := B) u₁ u₂
      = CategoryTheory.Bicategory.leftAdjointSquare.hcomp
          (TricategoryStruct.squareTensorRight
            (TricategoryData.rUnitInvNat (B := B) u₁) u₂).hom
          (CategoryTheory.Bicategory.leftAdjointSquare.hcomp
            (TricategoryData.assocNat (B := B) u₁ (𝟙 (𝟙 b)) u₂).hom
            (TricategoryStruct.squareTensorLeft u₁
              (TricategoryData.lUnitNat (B := B) u₂)).hom) := by
  dsimp only [TricategoryData.unitSrcNat,
    CategoryTheory.Bicategory.leftAdjointSquare.hcomp]
  bicategory

/-- `Mu` modification naturality at the canonical `BraidedDeloop C` instance.

Matches the generic `TricategoryCells.unitor_naturality` field with
`unitor := Mu.unitor C`. Bicategorical whiskering is qualified explicitly.
The proof keeps `unitSrc` folded until transport, normalizes the three
squares as whole isos `R0`/`A0`/`L0`, composes after
`unitSrcNat_hcomp_private` through the existing three-square HEq compositor
`leftAdjointSquare_hcomp₃_heq_iso`, strips only the outer sandwich, transfers
the complete sides before any unfolding, then closes the normalized cast-free
equality by structural unfolding plus `monoidal_coherence`. -/
private theorem unitor_naturality_private {a b c : BraidedDeloop C}
    {f f' : a ⟶ b} {g g' : b ⟶ c}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    Bicategory.whiskerLeft (u₁ ⊗ₜ u₂) (unitor C f' g').hom ≫
      TricategoryData.unitTgtNat (B := BraidedDeloop C) u₁ u₂ =
    TricategoryData.unitSrcNat (B := BraidedDeloop C) u₁ u₂ ≫
      Bicategory.whiskerRight (unitor C f g).hom (u₁ ⊗ₜ u₂) := by
  have hR := BraidedDeloop.rUnitInvNat_heq C a b f f' u₁
  have hL := BraidedDeloop.lUnitNat_heq C b c g g' u₂
  have hSrc := BraidedDeloop.unitSrc_eq C a b c f g
  have hSrc' := BraidedDeloop.unitSrc_eq C a b c f' g'
  have hMu : (unitor C f g).hom =
      eqToHom hSrc ≫ (CategoryTheory.monoidalIso
        (((𝟙_ C : C) ⊗ (𝟙_ C : C)) ⊗
          ((𝟙_ C : C) ⊗ ((𝟙_ C : C) ⊗ (𝟙_ C : C)))) (𝟙_ C : C)).hom ≫
        eqToHom (show (𝟙 (f ≫ g)) = (𝟙_ C : C) from rfl).symm := by
    simp only [unitor, Iso.trans_hom, eqToIso.hom, Iso.symm_hom, eqToIso.inv]
  have hMu' : (unitor C f' g').hom =
      eqToHom hSrc' ≫ (CategoryTheory.monoidalIso
        (((𝟙_ C : C) ⊗ (𝟙_ C : C)) ⊗
          ((𝟙_ C : C) ⊗ ((𝟙_ C : C) ⊗ (𝟙_ C : C)))) (𝟙_ C : C)).hom ≫
        eqToHom (show (𝟙 (f' ≫ g')) = (𝟙_ C : C) from rfl).symm := by
    simp only [unitor, Iso.trans_hom, eqToIso.hom, Iso.symm_hom, eqToIso.inv]
  let R0 : (u₁ ⊗ (𝟙_ C : C)) ≅ (𝟙_ C : C) ⊗ (u₁ ⊗ (𝟙_ C : C)) :=
    (MonoidalCategory.leftUnitor (u₁ ⊗ (𝟙_ C : C))).symm
  let A0 : (((u₁ ⊗ 𝟙 (𝟙 b)) ⊗ u₂) ⊗ (𝟙_ C : C)) ≅
      (𝟙_ C : C) ⊗ (u₁ ⊗ (𝟙 (𝟙 b) ⊗ u₂)) :=
    MonoidalCategory.rightUnitor ((u₁ ⊗ 𝟙 (𝟙 b)) ⊗ u₂) ≪≫
      MonoidalCategory.associator u₁ (𝟙 (𝟙 b)) u₂ ≪≫
        (MonoidalCategory.leftUnitor (u₁ ⊗ (𝟙 (𝟙 b) ⊗ u₂))).symm
  let L0 : (((𝟙_ C : C) ⊗ u₂) ⊗ (𝟙_ C : C)) ≅ (𝟙_ C : C) ⊗ u₂ :=
    MonoidalCategory.rightUnitor ((𝟙_ C : C) ⊗ u₂)
  let normMid : (((𝟙_ C : C) ⊗ (𝟙_ C : C)) ⊗
      ((𝟙_ C : C) ⊗ ((𝟙_ C : C) ⊗ (𝟙_ C : C)))) ⟶ (𝟙_ C : C) :=
    (CategoryTheory.monoidalIso
      (((𝟙_ C : C) ⊗ (𝟙_ C : C)) ⊗
        ((𝟙_ C : C) ⊗ ((𝟙_ C : C) ⊗ (𝟙_ C : C)))) (𝟙_ C : C)).hom
  let normR := TricategoryStruct.squareTensorRight R0 u₂
  let normL :=
    TricategoryStruct.squareTensorLeft (m := 𝟙 b ≫ g) (m' := 𝟙 b ≫ g') u₁ L0
  let normHmid :=
    CategoryTheory.Bicategory.leftAdjointSquare.hcomp A0.hom normL.hom
  let normH :=
    CategoryTheory.Bicategory.leftAdjointSquare.hcomp normR.hom normHmid
  let normLHS :=
    Bicategory.whiskerLeft (u₁ ⊗ₜ u₂) normMid ≫
      TricategoryData.unitTgtNat (B := BraidedDeloop C) u₁ u₂
  let normRHS :=
    normH ≫ Bicategory.whiskerRight normMid (u₁ ⊗ₜ u₂)
  have hR_old := BraidedDeloop.rUnit₂Inv_eq C a b f'
  have hR_new := BraidedDeloop.rUnit₂Inv_eq C a b f
  have hL_old := BraidedDeloop.lUnit₂_eq C b c g'
  have hL_new := BraidedDeloop.lUnit₂_eq C b c g
  have hR_sq : HEq
      (TricategoryStruct.squareTensorRight
        (TricategoryData.rUnitInvNat (B := BraidedDeloop C) u₁) u₂)
      normR :=
    TricategoryStruct.squareTensorRight_heq' hR_old hR_new _ _ hR u₂
  have hA_iso : HEq
      (TricategoryData.assocNat (B := BraidedDeloop C) u₁ (𝟙 (𝟙 b)) u₂) A0 :=
    BraidedDeloop.assocNat_heq C a b b c f f' (𝟙 b) (𝟙 b) g g' u₁
      (𝟙 (𝟙 b)) u₂
  have hL_sq : HEq
      (TricategoryStruct.squareTensorLeft u₁
        (TricategoryData.lUnitNat (B := BraidedDeloop C) u₂))
      normL :=
    TricategoryStruct.squareTensorLeft_heq' u₁ hL_old hL_new _ _ hL
  have h1 : TricategoryStruct.whiskerRight₂ (TricategoryData.rUnit₂Inv (B := BraidedDeloop C) f)
        g =
      TricategoryStruct.whiskerRight₂ (𝟙_ C : C) g :=
    congrArg (fun t => TricategoryStruct.whiskerRight₂ t g) hR_new
  have h2 : TricategoryStruct.whiskerRight₂ (TricategoryData.rUnit₂Inv (B := BraidedDeloop C) f')
        g' =
      TricategoryStruct.whiskerRight₂ (𝟙_ C : C) g' :=
    congrArg (fun t => TricategoryStruct.whiskerRight₂ t g') hR_old
  have h3 : TricategoryData.assoc₂ (B := BraidedDeloop C) f (𝟙 b) g =
      (𝟙_ C : C) :=
    BraidedDeloop.assoc₂_eq C a b b c f (𝟙 b) g
  have h4 : TricategoryData.assoc₂ (B := BraidedDeloop C) f' (𝟙 b) g' =
      (𝟙_ C : C) :=
    BraidedDeloop.assoc₂_eq C a b b c f' (𝟙 b) g'
  have h5 : TricategoryStruct.whiskerLeft₂ f (TricategoryData.lUnit₂ (B := BraidedDeloop C) g) =
      TricategoryStruct.whiskerLeft₂ f (𝟙_ C : C) :=
    congrArg (fun t => TricategoryStruct.whiskerLeft₂ f t) hL_new
  have h6 : TricategoryStruct.whiskerLeft₂ f' (TricategoryData.lUnit₂ (B := BraidedDeloop C) g') =
      TricategoryStruct.whiskerLeft₂ f' (𝟙_ C : C) :=
    congrArg (fun t => TricategoryStruct.whiskerLeft₂ f' t) hL_old
  have hNatEq :=
    (unitSrcNat_hcomp_private (B := BraidedDeloop C) u₁ u₂).trans
      (CategoryTheory.Bicategory.leftAdjointSquare_hcomp₃_heq_iso
        h1 h2 h3 h4 h5 h6 _ _ hR_sq _ _ hA_iso _ _ hL_sq)
  have hNat : HEq (TricategoryData.unitSrcNat (B := BraidedDeloop C) u₁ u₂)
      normH :=
    (heq_of_eq hNatEq).trans
      ((CategoryTheory.eqToHom_comp_heq _ _).trans
        (CategoryTheory.comp_eqToHom_heq _ _))
  have hMuHEq : HEq (unitor C f g).hom normMid :=
    (heq_of_eq hMu).trans
      ((CategoryTheory.eqToHom_comp_heq _ _).trans
        (CategoryTheory.comp_eqToHom_heq _ _))
  have hMu'HEq : HEq (unitor C f' g').hom normMid :=
    (heq_of_eq hMu').trans
      ((CategoryTheory.eqToHom_comp_heq _ _).trans
        (CategoryTheory.comp_eqToHom_heq _ _))
  have hLeft : HEq
      (Bicategory.whiskerLeft (u₁ ⊗ₜ u₂) (unitor C f' g').hom ≫
        TricategoryData.unitTgtNat (B := BraidedDeloop C) u₁ u₂)
      normLHS :=
    CategoryTheory.Bicategory.heq_whiskerLeft_comp rfl hSrc' rfl rfl hMu'HEq HEq.rfl
  have hRight : HEq
      (TricategoryData.unitSrcNat (B := BraidedDeloop C) u₁ u₂ ≫
        Bicategory.whiskerRight (unitor C f g).hom (u₁ ⊗ₜ u₂))
      normRHS :=
    CategoryTheory.Bicategory.heq_comp_whiskerRight hSrc rfl rfl
      (congrArg (fun t => (u₁ ⊗ₜ u₂) ≫ t) hSrc') hNat hMuHEq
  have hCore : normLHS = normRHS := by
    have hBraidHom : (β_ (u₁ ⊗ 𝟙_ C) (𝟙 g)).hom =
        (ρ_ (u₁ ⊗ 𝟙_ C)).hom ≫ (λ_ (u₁ ⊗ 𝟙_ C)).inv :=
      CategoryTheory.braiding_tensorUnit_right _
    have hBraid2Inv : (β_ (𝟙 f') (𝟙_ C ⊗ u₂)).inv =
        (ρ_ (𝟙_ C ⊗ u₂)).hom ≫ (λ_ (𝟙_ C ⊗ u₂)).inv :=
      CategoryTheory.braiding_inv_tensorUnit_left _
    simp only [normLHS, normRHS, normH, normHmid, normR, normL, normMid,
      R0, A0, L0,
      CategoryTheory.Bicategory.whiskerLeft,
      CategoryTheory.Bicategory.whiskerRight,
      TricategoryData.unitTgtNat,
      CategoryTheory.Bicategory.rightUnitor, CategoryTheory.Bicategory.leftUnitor,
      CategoryTheory.Bicategory.associator,
      TricategoryStruct.squareTensorRight, TricategoryStruct.squareTensorLeft,
      CategoryTheory.Bicategory.leftAdjointSquare.hcomp,
      Iso.trans_hom, Iso.symm_hom,
      compMap_eq_tensor, compMapComp_eq_middleFour,
      compMap₂Iso_eq_tensor, CategoryTheory.Iso.prod_hom,
      CategoryTheory.middleFourIso_hom_contains_braiding,
      CategoryTheory.middleFourIso_inv_eq, MonoidalCategory.tensorHom_def',
      Functor.mapIso_hom, MonoidalCategory.tensor_map,
      CategoryTheory.braiding_tensorUnit_right,
      CategoryTheory.braiding_inv_tensorUnit_left,
      Category.assoc]
    simp only [hBraidHom, hBraid2Inv]
    monoidal_coherence
  exact eq_of_heq (hLeft.trans ((heq_of_eq hCore).trans hRight.symm))

/-- `Mu` modification naturality at the canonical `BraidedDeloop C` instance.

Matches the generic `TricategoryCells.unitor_naturality` field with
`unitor := Mu.unitor C`. -/
theorem unitor_naturality {a b c : BraidedDeloop C} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    Bicategory.whiskerLeft (u₁ ⊗ₜ u₂) (unitor C f' g').hom ≫
      TricategoryData.unitTgtNat (B := BraidedDeloop C) u₁ u₂ =
    TricategoryData.unitSrcNat (B := BraidedDeloop C) u₁ u₂ ≫
      Bicategory.whiskerRight (unitor C f g).hom (u₁ ⊗ₜ u₂) :=
  unitor_naturality_private C u₁ u₂

end Mu
end BraidedDeloop
end CategoryTheory
