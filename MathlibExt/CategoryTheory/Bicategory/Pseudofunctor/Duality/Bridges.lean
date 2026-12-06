/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import Mathlib.CategoryTheory.Bicategory.Product
public import MathlibExt.CategoryTheory.Bicategory.Duality.Co
public import MathlibExt.CategoryTheory.Bicategory.Duality.Coop
public import MathlibExt.CategoryTheory.Transport

/-!
# Product bridges for pseudofunctor duality

This file provides small bridge lemmas reused by the `Co` and `Coop` pseudofunctor
duals. The product commutation results are definitional and carry no additional
theory assumptions.

For the generic square-conjugation helper `Iso.conj_sq` now housed in
`MathlibExt.CategoryTheory.Transport`, see its docstring there. That lemma is
imported through the generic transport module, so downstream consumers of this
file continue to have `Iso.conj_sq` available; its canonical home is documented
as `MathlibExt.CategoryTheory.Transport`.

## Main definitions

* `co_prod` and `coop_prod`: the bicategory instance for the binary product
  commutes with `Co` and `Coop` on the nose, identifying
  `Co X × Co Y` with `Co (X × Y)` and `Coop X × Coop Y` with `Coop (X × Y)`.

## Design notes

* `co_prod` and `coop_prod` are stated as equality of inferred `Bicategory`
  instances; both sides reduce definitionally, so the proof is `rfl`.
* `co_prod` and `coop_prod` remain public definitional instance-equality
  bridges because product-domain duality for `Bicat`/`Gray` composition
  relies on this commutation.

-/

@[expose] public section

namespace CategoryTheory

universe w v u

section ProdBridges

variable {X : Type u} [Bicategory.{w, v} X] {Y : Type u} [Bicategory.{w, v} Y]

/-- `Co` commutes with binary products of bicategories, on the nose. -/
theorem co_prod :
    (inferInstance : Bicategory (Co X × Co Y)) = (inferInstance : Bicategory (Co (X × Y))) :=
  rfl

/-- `Coop` commutes with binary products of bicategories, on the nose. -/
theorem coop_prod :
    (inferInstance : Bicategory (Coop X × Coop Y)) =
      (inferInstance : Bicategory (Coop (X × Y))) :=
  rfl

end ProdBridges

end CategoryTheory
