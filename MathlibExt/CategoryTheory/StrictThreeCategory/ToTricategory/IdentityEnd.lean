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

public import MathlibExt.CategoryTheory.StrictThreeCategory.ToTricategory.Struct
public import MathlibExt.CategoryTheory.StrictThreeCategory.IdentityEnd

/-!
# Wrapper identity-end bridge (X4)

For a strict 3-category `C` and `a : AsTricategory C`, this is the small exact
bridge needed by X8 between the identity-1-cell 2-endomorphism category in the
weak wrapper and the accepted strict symmetric target
`C.Two (C.idOne a) (C.idOne a)` from `StrictThreeCategory.IdentityEnd`.

Category structure is the accepted `homTwoCategory` (the canonical
`EndMonoidal` category, also exposed as compatibility `identityEndCategory`);
there is no second installed category. Monoidal structure is Mathlib
`EndMonoidal` (exposed as compatibility `identityEndMonoidalStruct` /
`identityEndMonoidal`), so tensor objects, unit, whiskerings, associator, and
unitors remain definitional, while tensor morphisms coincide with strict
1-composition only through the propositional bridge
`identityEnd_tensorHom_eq_compThreeOne`.

Definitional facts (`rfl` below, proved from accepted Hom/Struct only):

* carriers coincide: the wrapper hom-type at the identity 1-cell is
  `C.Two (C.idOne a) (C.idOne a)`;
* identity 1-cells coincide: `structId C a` and `TricategoryStruct.id' a` are
  `C.idOne a`;
* hom-category structure is the canonical `homTwoCategory`: `Hom` is
  `C.Three`, `id` is `C.idThree`, `comp` is `C.compThreeTwo`; the
  `identityEndCategory` compatibility projections agree definitionally;
* tensor operations coincide definitionally on objects via `C.compTwoOne`
  and on strict morphisms via `C.compThreeOne`
  (bicategorical 1-composition is the monoidal tensor);
* braiding coincides: `identityEndBraiding` is `eqToIso` of
  `C.eckmannHilton_comm`, pinned against the canonical hom category.

Propositional bridge (proved, not `rfl`):

* monoidal `tensorHom` equals `C.compThreeOne` via
  `identityEnd_tensorHom_eq_compThreeOne`; the reverse
  `identityEndTensorMor`-to-`tensorHom` bridge is also exposed for X8.

Only the minimal equality-induced transport is exposed: the carrier abbrev,
`rfl` projection lemmas, the tensor/braiding projection lemmas X8 needs
to move its comparison into the strict symmetric target, and the single
propositional tensor-morphism bridge. Existing instances
are reused via explicit projection; no structure is rebuilt and no new
typeclass instances are introduced.

Nonclaims: the unfinished full tricategory instance (`TricategoryData`,
`TricategoryCells`, associator/unit adjoint equivalences, pentagon/unit
axioms), any strict-functor conversion, and any double-braiding or symmetry
consequence beyond the accepted `identityEndSymmetric` instance. No
`Subsingleton` on carriers, no placeholders, no custom axioms, no `unsafe`,
no `native_decide`. The `AsTricategory C` wrapper is preserved in all public
typeclass-facing binders.
-/

@[expose] public section

namespace CategoryTheory
namespace StrictThreeCategory

universe u v w x

variable (C : StrictThreeCategory.{u, v, w, x}) (a : AsTricategory C)

/-- Wrapper identity-end carrier: 2-loops on the wrapper identity 1-cell.

Definitionally `C.Two (C.idOne a) (C.idOne a)`; the `AsTricategory C` wrapper
is preserved in the binder. -/
public abbrev wrapperIdentityEndCarrier : Type w :=
  C.Two (C.idOne a) (C.idOne a)

/-- Carrier projection is definitional. -/
public theorem wrapper_carrier_eq :
    wrapperIdentityEndCarrier C a = C.Two (C.idOne a) (C.idOne a) :=
  rfl

/-- Wrapper `structId` projection is definitionally the strict identity. -/
public theorem wrapper_structId_eq : structId C a = C.idOne a :=
  rfl

/-- Tricategory-structure identity at `a` is definitionally the strict identity. -/
public theorem wrapper_tricategory_id_eq :
    TricategoryStruct.id' (B := AsTricategory C) a = C.idOne a :=
  rfl

/-- Wrapper hom-category `Hom` (via accepted `homTwoCategory`) is
definitionally strict 3-cells. -/
public theorem wrapper_homTwoCategory_hom_eq
    (X Y : C.Two (C.idOne a) (C.idOne a)) :
    (homTwoCategory (C := C) (a := a) (b := a)
      (f := C.idOne a) (g := C.idOne a)).Hom X Y = C.Three X Y :=
  rfl

/-- Compatibility `identityEndCategory` `Hom` is definitionally the canonical
`homTwoCategory` `Hom` (hence strict 3-cells); there is no second installed
category. -/
public theorem wrapper_identityEndCategory_hom_eq
    (X Y : C.Two (C.idOne a) (C.idOne a)) :
    (identityEndCategory C a).Hom X Y =
      (homTwoCategory (C := C) (a := a) (b := a)
        (f := C.idOne a) (g := C.idOne a)).Hom X Y :=
  rfl

/-- Wrapper hom-category `id` is definitionally the strict identity 3-cell. -/
public theorem wrapper_homTwoCategory_id_eq
    (X : C.Two (C.idOne a) (C.idOne a)) :
    (homTwoCategory (C := C) (a := a) (b := a)
      (f := C.idOne a) (g := C.idOne a)).id X = C.idThree X :=
  rfl

/-- Compatibility `identityEndCategory` `id` is definitionally the canonical
`homTwoCategory` `id` (hence the strict identity 3-cell). -/
public theorem wrapper_identityEndCategory_id_eq
    (X : C.Two (C.idOne a) (C.idOne a)) :
    (identityEndCategory C a).id X =
      (homTwoCategory (C := C) (a := a) (b := a)
        (f := C.idOne a) (g := C.idOne a)).id X :=
  rfl

/-- Wrapper hom-category `comp` is definitionally strict 2-composition. -/
public theorem wrapper_homTwoCategory_comp_eq
    {X Y Z : C.Two (C.idOne a) (C.idOne a)}
    (f : C.Three X Y) (g : C.Three Y Z) :
    (homTwoCategory (C := C) (a := a) (b := a)
      (f := C.idOne a) (g := C.idOne a)).comp f g =
      C.compThreeTwo f g :=
  rfl

/-- Compatibility `identityEndCategory` `comp` is definitionally the canonical
`homTwoCategory` `comp` (hence strict 2-composition). -/
public theorem wrapper_identityEndCategory_comp_eq
    {X Y Z : C.Two (C.idOne a) (C.idOne a)}
    (f : C.Three X Y) (g : C.Three Y Z) :
    (identityEndCategory C a).comp f g =
      (homTwoCategory (C := C) (a := a) (b := a)
        (f := C.idOne a) (g := C.idOne a)).comp f g :=
  rfl

/-- Strict tensor on objects coincides with 1-composition of 2-loops. -/
public theorem wrapper_tensorObj_eq (X Y : C.Two (C.idOne a) (C.idOne a)) :
    identityEndTensor C a X Y = C.compTwoOne X Y :=
  rfl

/-- Accepted monoidal `tensorObj` is definitionally 1-composition. -/
public theorem wrapper_monoidal_tensorObj_eq
    (X Y : C.Two (C.idOne a) (C.idOne a)) :
    (identityEndMonoidalStruct C a).tensorObj X Y = C.compTwoOne X Y :=
  rfl

/-- Strict tensor projection on morphisms is definitionally 1-composition. -/
public theorem wrapper_tensorMor_eq
    {X Y Z W : C.Two (C.idOne a) (C.idOne a)}
    (f : C.Three X Y) (g : C.Three Z W) :
    identityEndTensorMor C a f g = C.compThreeOne f g :=
  rfl

/-- Accepted monoidal `tensorHom` equals 1-composition via the canonical
bridge `identityEnd_tensorHom_eq_compThreeOne` (propositional, not `rfl`).
Public orientation is preserved. -/
public theorem wrapper_monoidal_tensorHom_eq
    {W X Y Z : C.Two (C.idOne a) (C.idOne a)}
    (f : C.Three W X) (g : C.Three Y Z) :
    (identityEndMonoidalStruct C a).tensorHom f g = C.compThreeOne f g :=
  identityEnd_tensorHom_eq_compThreeOne C a f g

/-- Reverse bridge for X8 clients: the definitionally strict
`identityEndTensorMor` equals the canonical monoidal `tensorHom`. -/
public theorem wrapper_identityEndTensorMor_eq_tensorHom
    {X Y Z W : C.Two (C.idOne a) (C.idOne a)}
    (f : C.Three X Y) (g : C.Three Z W) :
    identityEndTensorMor C a f g =
      (identityEndMonoidalStruct C a).tensorHom f g := by
  have hStrict : identityEndTensorMor C a f g = C.compThreeOne f g :=
    wrapper_tensorMor_eq C a f g
  have hBridge : (identityEndMonoidalStruct C a).tensorHom f g =
      C.compThreeOne f g :=
    wrapper_monoidal_tensorHom_eq C a f g
  exact hStrict.trans hBridge.symm

/-- Accepted monoidal unit is definitionally the strict identity 2-cell. -/
public theorem wrapper_monoidal_unit_eq :
    (identityEndMonoidalStruct C a).tensorUnit = C.idTwo (C.idOne a) :=
  rfl

/-- Strict unit projection is definitionally the identity 2-cell. -/
public theorem wrapper_identityEndUnit_eq :
    identityEndUnit C a = C.idTwo (C.idOne a) :=
  rfl

/-- Braiding projection is definitionally the Eckmann--Hilton isomorphism,
pinned against the canonical `homTwoCategory` with no new instance. -/
public theorem wrapper_braiding_eq (X Y : C.Two (C.idOne a) (C.idOne a)) :
    identityEndBraiding C a X Y =
      @eqToIso _ (homTwoCategory (C := C) (a := a) (b := a)
        (f := C.idOne a) (g := C.idOne a)) _ _ (C.eckmannHilton_comm X Y) :=
  rfl

/-- Monoidal braiding morphism is definitionally the Eckmann--Hilton transport,
pinned against the canonical `homTwoCategory` `CategoryStruct` with no new
instance. -/
public theorem wrapper_braidingMor_eq (X Y : C.Two (C.idOne a) (C.idOne a)) :
    identityEndBraidingMor C a X Y =
      @eqToHom _ (@Category.toCategoryStruct _ (homTwoCategory (C := C)
        (a := a) (b := a) (f := C.idOne a) (g := C.idOne a))) _ _
        (C.eckmannHilton_comm X Y) :=
  rfl

end StrictThreeCategory
end CategoryTheory
