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
import MathlibExt.CategoryTheory.Tricategory.Duality.Op
import MathlibExt.CategoryTheory.Tricategory.Basic

/-!
# Tests for `TriDual.Op` at the root

Minimal smoke for the opposite tricategory: involution plus `TricategoryStruct`
instance existence. The `rfl` reversal equations (`hom_eq`, `comp_eq`, `id_eq`)
are already pinned by examples in production
(`MathlibExt/CategoryTheory/Tricategory/Duality/Op.lean`) and counted as
implicit tests. No terminal-only tests.
-/

namespace CategoryTheory.TriDual.Op

open Bicategory TricategoryStruct

universe x w v u

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B]

/-- `Op` is involutive on the nose. -/
example : Op (Op B) = B :=
  op_op

/-- The opposite `TricategoryStruct` instance exists. -/
example : TricategoryStruct.{x, w, v, u} (Op B) :=
  inferInstance

end CategoryTheory.TriDual.Op
