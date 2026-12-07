/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Strictification.Comparison.Unit
public import MathlibExt.CategoryTheory.Bicategory.Strictification.Comparison.Counit

/-!
# Specified quasi-inverse for bicategory strictification

The evaluation pseudofunctor has the singleton pseudofunctor as a specified
quasi-inverse. The unit and counit comparisons are the constructed adjoint
equivalences, with their actual strong transformations and loop modifications.

This supplies the native quasi-inverse formulation of biequivalence. It does
not construct the additional global triangle modifications or the two axioms
of a biadjoint biequivalence.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.StrictificationHom

open Quiver Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe w v u

variable {B : Type u} [instB : Bicategory.{w, v} B]

/-- The singleton pseudofunctor, equipped with the specified unit and counit
adjoint equivalences, is a quasi-inverse to evaluation. -/
def evaluationQuasiInverse :
    let S := @stringBicategory B instB
    letI : Bicategory.{w, max u v} (Paths B) := S
    @Pseudofunctor.QuasiInverse (Paths B) S
      B instB (@evaluationPseudofunctor B instB) := by
  let S := @stringBicategory B instB
  letI : Bicategory.{w, max u v} (Paths B) := S
  exact {
    inverse := @singletonPseudofunctor B instB
    unitEquiv := (@unitAdjointEquivalence B instB).symm
    counitEquiv := @counitAdjointEquivalence B instB
  }

/-- The chosen inverse is literally the singleton pseudofunctor. -/
@[simp]
theorem evaluationQuasiInverse_inverse :
    letI : Bicategory.{w, max u v} (Paths B) := @stringBicategory B instB
    (@evaluationQuasiInverse B instB).inverse = @singletonPseudofunctor B instB :=
  rfl

/-- The unit comparison is the inverse of the constructed unit adjoint equivalence. -/
@[simp]
theorem evaluationQuasiInverse_unitEquiv :
    letI : Bicategory.{w, max u v} (Paths B) := @stringBicategory B instB
    (@evaluationQuasiInverse B instB).unitEquiv =
      (@unitAdjointEquivalence B instB).symm :=
  rfl

/-- The counit comparison is the constructed counit adjoint equivalence. -/
@[simp]
theorem evaluationQuasiInverse_counitEquiv :
    letI : Bicategory.{w, max u v} (Paths B) := @stringBicategory B instB
    (@evaluationQuasiInverse B instB).counitEquiv =
      @counitAdjointEquivalence B instB :=
  rfl

end CategoryTheory.Bicategory.StrictificationHom
