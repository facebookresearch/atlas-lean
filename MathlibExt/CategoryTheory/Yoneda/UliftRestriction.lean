/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Yoneda

/-!
# Restriction of universe-raised representables

For `F : C ⥤ D`, the canonical comparison sends `ULift.up f` to `ULift.up (F.map f)`.
It is natural in the represented object and the contravariant probe.
If `F` is fully faithful, its inverse sends `ULift.up g` to `ULift.up (hF.preimage g)`.
The source and target hom universes and the extra value universe remain independent.
With no extra universe (`w = 0`), the resulting isomorphism agrees with Mathlib's
`Functor.FullyFaithful.compUliftYonedaCompWhiskeringLeft`.
-/

@[expose] public section

namespace CategoryTheory

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable (F : C ⥤ D)

/-- For every `X : C`, `uliftYonedaMap (𝟭 C) X = 𝟙 (uliftYoneda.obj X)`: its point maps send
`ULift.up f` to `ULift.up f`. -/
@[simp]
theorem uliftYonedaMap_id (X : C) :
    uliftYonedaMap.{w} (𝟭 C) X = 𝟙 _ := by
  ext Y x
  rfl

/-- For `F : C ⥤ D`, `G : D ⥤ E` and `X : C`, with values in `Type (max v₁ v₂ v₃ w)`,
`uliftYonedaMap (F ⋙ G) X =
uliftYonedaMap F X ≫ Functor.whiskerLeft F.op (uliftYonedaMap G (F.obj X))`. -/
theorem uliftYonedaMap_comp {E : Type u₃} [Category.{v₃} E] (G : D ⥤ E) (X : C) :
    uliftYonedaMap.{max v₁ v₂ v₃ w} (F ⋙ G) X =
      uliftYonedaMap.{max v₁ v₂ v₃ w} F X ≫
        Functor.whiskerLeft F.op (uliftYonedaMap.{max v₁ v₂ v₃ w} G (F.obj X)) := by
  ext Y x
  rfl

namespace Functor

/-- For categories `C` and `D` with hom universes `v₁` and `v₂`, an arbitrary `F : C ⥤ D`
and independent universe `w`, this natural transformation has source
`uliftYoneda.{max v₂ w}` and target the restriction along `F.op` of
`F ⋙ uliftYoneda.{max v₁ w}`, both valued in `Type (max v₁ v₂ w)`.
At represented object `X` and probe `Y`, it sends `ULift.up (f : Y ⟶ X)` to
`ULift.up (F.map f)`. Naturality in the probe is compatibility with precomposition;
naturality in the represented object is compatibility with postcomposition. -/
def uliftYonedaComparison :
    CategoryTheory.uliftYoneda.{max v₂ w} ⟶
      F ⋙ CategoryTheory.uliftYoneda.{max v₁ w} ⋙
        (whiskeringLeft Cᵒᵖ Dᵒᵖ (Type max v₁ v₂ w)).obj F.op where
  app X := CategoryTheory.uliftYonedaMap.{w} F X
  naturality X Y f := by
    ext U x
    exact congrArg ULift.up (F.map_comp x.down f)

/-- The component equation is
`(F.uliftYonedaComparison).app X = CategoryTheory.uliftYonedaMap F X`. -/
@[simp]
theorem uliftYonedaComparison_app (X : C) :
    (F.uliftYonedaComparison.{w}).app X = CategoryTheory.uliftYonedaMap.{w} F X := rfl

namespace FullyFaithful

variable {F}

/-- If `hF : F.FullyFaithful`, then for every `X : C` the natural transformation
`uliftYonedaMap F X`, whose point maps are `ULift.up f ↦ ULift.up (F.map f)`, is an
isomorphism with values in `Type (max v₁ v₂ w)`. -/
theorem isIso_uliftYonedaMap (hF : F.FullyFaithful) (X : C) :
    IsIso (CategoryTheory.uliftYonedaMap.{w} F X) := by
  let : ∀ Y, IsIso ((CategoryTheory.uliftYonedaMap.{w} F X).app Y) :=
    fun Y ↦ (isIso_iff_bijective _).2
      (Equiv.ulift.trans (hF.homEquiv.trans Equiv.ulift.symm)).bijective
  exact NatIso.isIso_of_isIso_app _

/-- If `hF : F.FullyFaithful`, then `F.uliftYonedaComparison` is an isomorphism of functors
`C ⥤ (Cᵒᵖ ⥤ Type (max v₁ v₂ w))`. -/
theorem isIso_uliftYonedaComparison (hF : F.FullyFaithful) :
    IsIso (F.uliftYonedaComparison.{w}) := by
  let : ∀ X, IsIso ((F.uliftYonedaComparison.{w}).app X) :=
    fun X ↦ hF.isIso_uliftYonedaMap X
  exact NatIso.isIso_of_isIso_app _

/-- For `hF : F.FullyFaithful`, the natural isomorphism
`F ⋙ uliftYoneda.{max v₁ w} ⋙ (whiskeringLeft Cᵒᵖ Dᵒᵖ (Type (max v₁ v₂ w))).obj F.op ≅
uliftYoneda.{max v₂ w}` sends `ULift.up g`, for `g : F.obj Y ⟶ F.obj X`, forward to
`ULift.up (hF.preimage g)`. Its inverse is `F.uliftYonedaComparison`, sending `ULift.up f` to
`ULift.up (F.map f)`. -/
noncomputable def compUliftYonedaRestrictionIso (hF : F.FullyFaithful) :
    F ⋙ CategoryTheory.uliftYoneda.{max v₁ w} ⋙
        (whiskeringLeft Cᵒᵖ Dᵒᵖ (Type max v₁ v₂ w)).obj F.op ≅
      CategoryTheory.uliftYoneda.{max v₂ w} :=
  letI := hF.isIso_uliftYonedaComparison.{w}
  (asIso (F.uliftYonedaComparison.{w})).symm

/-- For `hF : F.FullyFaithful`, represented object `X` and probe `Y : Cᵒᵖ`, the forward
component of `compUliftYonedaRestrictionIso` maps `ULift.up g`, for
`g : F.obj Y.unop ⟶ F.obj X`, to `ULift.up (hF.preimage g)`.
Both sides take values in the common universe `Type (max v₁ v₂ w)`. -/
@[simp]
theorem compUliftYonedaRestrictionIso_hom_app_app (hF : F.FullyFaithful)
    (X : C) (Y : Cᵒᵖ) (g : F.obj Y.unop ⟶ F.obj X) :
    (((hF.compUliftYonedaRestrictionIso.{w}).hom.app X).app Y) (ULift.up g) =
      ULift.up (hF.preimage g) := by
  have h := congrArg (fun a ↦ (a.app Y) (ULift.up (hF.preimage g)))
    ((hF.compUliftYonedaRestrictionIso.{w}).inv_hom_id_app X)
  change (((hF.compUliftYonedaRestrictionIso.{w}).hom.app X).app Y)
      (ULift.up (F.map (hF.preimage g))) = ULift.up (hF.preimage g) at h
  simpa only [hF.map_preimage] using h

/-- The inverse equation is
`(hF.compUliftYonedaRestrictionIso).inv = F.uliftYonedaComparison`, whose point maps are
`ULift.up f ↦ ULift.up (F.map f)`. -/
@[simp]
theorem compUliftYonedaRestrictionIso_inv (hF : F.FullyFaithful) :
    (hF.compUliftYonedaRestrictionIso.{w}).inv = F.uliftYonedaComparison.{w} := rfl

end FullyFaithful

end Functor

end CategoryTheory
