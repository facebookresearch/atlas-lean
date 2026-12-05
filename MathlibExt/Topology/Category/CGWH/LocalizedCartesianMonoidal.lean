/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Category.CGWH.LocalizedProductUniversalProperty

/-!
# The existing localized CGWH tensor is cartesian

The original arrows to `CGWH.point` descend, making its actual image terminal. The existing
coherent tensor is cartesian with the previously proved product cones and the same point as unit.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v uD vD

open CategoryTheory Limits MorphismProperty MonoidalCategory
open scoped CategoryTheory.Prod

namespace CGWH

local notation "W" => CGWH.weakHomotopyEquivalences

/-- The original map to the native point, natural in the original space. -/
def pointSetToPoint : 𝟭 CGWH.{u, v} ⟶ (Functor.const CGWH.{u, v}).obj CGWH.point where
  app := CGWH.point_isTerminal.from
  naturality := fun _ _ _ => CGWH.point_isTerminal.hom_ext _ _

variable {D : Type uD} [Category.{vD} D] (loc : CGWH.{u, v} ⥤ D)
  [loc.IsLocalization (W : MorphismProperty CGWH.{u, v})]

local notation "fromC" => pointSetToPoint
local notation "constC" => Functor.obj (Functor.const CGWH) CGWH.point
local notation "constD" => Functor.obj (Functor.const D) (loc.obj CGWH.point)

local instance pointConstLifting : Localization.Lifting loc W (constC ⋙ loc) constD :=
  ⟨NatIso.ofComponents (fun _ => Iso.refl _)⟩

/-- The actual natural map to the localized point, descended from the original maps. -/
def localizedToPoint : 𝟭 D ⟶ constD :=
  Localization.liftNatTrans loc W loc (constC ⋙ loc) (𝟭 D) constD
    (Functor.whiskerRight fromC loc)

/-- On an original space, the descended map is localization of the original terminal map. -/
theorem localizedToPoint_app (X : CGWH.{u, v}) :
    (localizedToPoint loc).app (loc.obj X) = loc.map (CGWH.point_isTerminal.from X) := by
  have h := Localization.liftNatTrans_app loc W loc (constC ⋙ loc) (𝟭 D) constD
    (Functor.whiskerRight fromC loc) X
  change (localizedToPoint loc).app (loc.obj X) = 𝟙 _ ≫
    loc.map (CGWH.point_isTerminal.from X) ≫ 𝟙 _ at h
  simpa only [Category.id_comp, Category.comp_id] using h

/-- The image of the original CGWH point is terminal in the weak-homotopy localization. -/
def localizedPointIsTerminal : IsTerminal (loc.obj CGWH.point) :=
  IsTerminal.ofUniqueHom (fun A => (localizedToPoint loc).app A) (fun A f => by
    have h := (localizedToPoint loc).naturality f
    have hid : (localizedToPoint loc).app (loc.obj CGWH.point) = 𝟙 _ :=
      (localizedToPoint_app loc CGWH.point).trans
        ((congrArg (fun k => loc.map k) (CGWH.point_isTerminal.hom_ext _ _)).trans (loc.map_id _))
    change f ≫ (localizedToPoint loc).app (loc.obj CGWH.point) =
      (localizedToPoint loc).app A ≫ 𝟙 _ at h
    rw [hid, Category.comp_id] at h
    exact (Category.comp_id f).symm.trans h)

/-- The terminal witness retains the original terminal arrows. -/
theorem localizedPointIsTerminal_from (X : CGWH.{u, v}) :
    (localizedPointIsTerminal loc).from (loc.obj X) = loc.map (CGWH.point_isTerminal.from X) :=
  localizedToPoint_app loc X

section Cartesian

local notation "E" => LocalizedPointProductCategory loc
local notation "L" => pointProductLocalization loc
local notation "tLink" => localizedPointSetProductIsoTensor loc
local notation "fstT" => localizedPointProductTensorFst loc
local notation "sndT" => localizedPointProductTensorSnd loc

/-- The unchanged tensor unit is the image of the original CGWH point. -/
theorem localizedPointProduct_unit_obj : (𝟙_ E) = (L).obj CGWH.point := rfl

/-- The existing monoidal unit is terminal, witnessed by the same point maps. -/
abbrev localizedPointProductUnitIsTerminal : IsTerminal (𝟙_ E) :=
  localizedPointIsTerminal (L)

local notation "terminal" => localizedPointProductUnitIsTerminal loc

private def tensorFstNat : tensor E ⟶ CategoryTheory.Prod.fst E E :=
  (tLink).inv ≫ localizedPointSetProductFst (L)

private def tensorSndNat : tensor E ⟶ CategoryTheory.Prod.snd E E :=
  (tLink).inv ≫ localizedPointSetProductSnd (L)

private theorem tensorFst_at_unit (A : E) : fstT A (𝟙_ E) = (ρ_ A).hom := by
  let _ := Localization.essSurj (L) W
  let X := (L).objPreimage A
  let e := (L).objObjPreimageIso A
  have hp : fstT ((L).obj X) (𝟙_ E) = (ρ_ ((L).obj X)).hom :=
    (localizedPointProductTensor_projections loc X CGWH.point).1.trans
      (localizedPointProduct_rightUnitor loc X).symm
  have h := (tensorFstNat loc).naturality
    ((e.hom, 𝟙 (𝟙_ E)) : ((L).obj X, 𝟙_ E) ⟶ (A, 𝟙_ E))
  change (e.hom ⊗ₘ 𝟙 (𝟙_ E)) ≫ fstT A (𝟙_ E) = fstT ((L).obj X) (𝟙_ E) ≫ e.hom at h
  rw [tensorHom_id, hp] at h
  exact (cancel_epi (e.hom ▷ (𝟙_ E))).mp (h.trans (rightUnitor_naturality e.hom).symm)

private theorem tensorSnd_at_unit (B : E) : sndT (𝟙_ E) B = (λ_ B).hom := by
  let _ := Localization.essSurj (L) W
  let Y := (L).objPreimage B
  let e := (L).objObjPreimageIso B
  have hp : sndT (𝟙_ E) ((L).obj Y) = (λ_ ((L).obj Y)).hom :=
    (localizedPointProductTensor_projections loc CGWH.point Y).2.trans
      (localizedPointProduct_leftUnitor loc Y).symm
  have h := (tensorSndNat loc).naturality
    ((𝟙 (𝟙_ E), e.hom) : (𝟙_ E, (L).obj Y) ⟶ (𝟙_ E, B))
  change (𝟙 (𝟙_ E) ⊗ₘ e.hom) ≫ sndT (𝟙_ E) B = sndT (𝟙_ E) ((L).obj Y) ≫ e.hom at h
  rw [id_tensorHom, hp] at h
  exact (cancel_epi ((𝟙_ E) ◁ e.hom)).mp (h.trans (leftUnitor_naturality e.hom).symm)

/-- The previously descended first projection is the canonical right-unitor projection. -/
theorem localizedPointProduct_fst_def (A B : E) :
    fstT A B = A ◁ (terminal).from B ≫ (ρ_ A).hom := by
  have h := (tensorFstNat loc).naturality
    ((𝟙 A, (terminal).from B) : (A, B) ⟶ (A, 𝟙_ E))
  change (𝟙 A ⊗ₘ (terminal).from B) ≫ fstT A (𝟙_ E) = fstT A B ≫ 𝟙 A at h
  rw [id_tensorHom, tensorFst_at_unit, Category.comp_id] at h
  exact h.symm

/-- The previously descended second projection is the canonical left-unitor projection. -/
theorem localizedPointProduct_snd_def (A B : E) :
    sndT A B = (terminal).from A ▷ B ≫ (λ_ B).hom := by
  have h := (tensorSndNat loc).naturality
    (((terminal).from A, 𝟙 B) : (A, B) ⟶ (𝟙_ E, B))
  change ((terminal).from A ⊗ₘ 𝟙 B) ≫ sndT (𝟙_ E) B = sndT A B ≫ 𝟙 B at h
  rw [tensorHom_id, tensorSnd_at_unit, Category.comp_id] at h
  exact h.symm

/-- The existing localized tensor and unit are cartesian, with the literal binary cones and point.
This equips the existing monoidal structure rather than choosing a new one. -/
@[instance_reducible]
def localizedPointProductCartesian : CartesianMonoidalCategory E where
  toMonoidalCategory := inferInstance
  isTerminalTensorUnit := terminal
  fst := fstT
  snd := sndT
  fst_def := localizedPointProduct_fst_def loc
  snd_def := localizedPointProduct_snd_def loc
  tensorProductIsBinaryProduct := localizedPointProductTensorIsLimit loc

/-- The cartesian structure uses exactly the previous tensor, associator, unit and unitors. -/
theorem localizedPointProductCartesian_toMonoidal :
    (localizedPointProductCartesian loc).toMonoidalCategory =
      (inferInstance : MonoidalCategory E) :=
  rfl

/-- The cartesian structure retains the two projections through the original localization chart. -/
theorem localizedPointProductCartesian_projections (X Y : CGWH.{u, v}) :
    letI := localizedPointProductCartesian loc
    (CartesianMonoidalCategory.fst ((L).obj X) ((L).obj Y) =
      (localizedPointProductChart loc X Y).hom ≫ (L).map Limits.prod.fst) ∧
    (CartesianMonoidalCategory.snd ((L).obj X) ((L).obj Y) =
      (localizedPointProductChart loc X Y).hom ≫ (L).map Limits.prod.snd) :=
  localizedPointProductTensor_projections loc X Y

/-- The sealed braiding is the cartesian braiding for the unchanged monoidal structure. -/
theorem localizedPointProductCartesian_braiding :
    letI := localizedPointProductCartesian loc
    instBraidedLocalizedPointProduct loc =
      (BraidedCategory.ofCartesianMonoidalCategory : BraidedCategory E) := by
  let _ := localizedPointProductCartesian loc
  exact Subsingleton.elim _ _

end Cartesian

end CGWH
