/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Basic

/-! Two chosen adjoint inverses preserve the entire original equivalence. -/

@[expose] public section

namespace CategoryTheory.Bicategory.Equivalence

universe w v u

/-- Both inverse choices return the entire original equivalence and all its adjoint caps. -/
theorem symm'_symm' {C : Type u} [Bicategory.{w, v} C]
    {a b : C} (E : Equivalence a b) : E.symm'.symm' = E := by
  cases E
  rfl

end CategoryTheory.Bicategory.Equivalence
