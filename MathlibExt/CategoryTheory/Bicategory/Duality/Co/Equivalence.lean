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

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import MathlibExt.CategoryTheory.Bicategory.Duality.Co

/-!
# The `co` dual of a bicategorical equivalence

This module constructs `e.co : Co.of a ≌ Co.of b` from `e : a ≌ b`.

The hom and inv 1-cells are carried on the nose; the unit and counit
isomorphisms are reversed (hom ↔ inv) because `Co` reverses 2-cells.
The triangle identity transports via `Iso.inv`.

## Main definitions

* `CategoryTheory.Bicategory.Equivalence.co` – the 2-cell dual of an equivalence.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

namespace Bicategory

namespace Equivalence

/-- The 2-cell dual of an adjoint equivalence.

`Co` fixes 1-cells and reverses 2-cells, so `hom` and `inv` stay the same
while `unit` and `counit` have their `hom`/`inv` swapped. -/
def co (e : a ≌ b) : Co.of a ≌ Co.of b where
  hom := e.hom
  inv := e.inv
  unit :=
    { hom := e.unit.inv
      inv := e.unit.hom
      hom_inv_id := e.unit.hom_inv_id
      inv_hom_id := e.unit.inv_hom_id }
  counit :=
    { hom := e.counit.inv
      inv := e.counit.hom
      hom_inv_id := e.counit.hom_inv_id
      inv_hom_id := e.counit.inv_hom_id }
  left_triangle := Iso.ext (congrArg Iso.inv e.left_triangle)

end Equivalence

end Bicategory

end CategoryTheory
