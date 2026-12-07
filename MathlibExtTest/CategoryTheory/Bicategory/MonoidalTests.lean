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

import MathlibExt.CategoryTheory.Bicategory.Monoidal
/-!
# Monoidal bicategory tests

Representative coherence and constructor tests for `MonoidalBicategory`.
-/
namespace CategoryTheory

open Bicategory Pseudofunctor Pseudofunctor.StrongTrans
open scoped Pseudofunctor.StrongTrans

open MonoidalBicategoryStruct MonoidalBicategoryData MonoidalBicategoryCells

universe w v u

variable {M : Type u} [Bicategory.{w, v} M]
  [MonoidalBicategory.{w, v, u} M]

/-- Test that associator components elaborate and have correct type. -/
example (f g h : M) : ten (ten f g) h ⟶ ten f (ten g h) := α₂ f g h

/-- Test left unitor component. -/
example (f : M) : ten tensorUnit f ⟶ f := l₂ f

/-- Test right unitor inverse component. -/
example (f : M) : f ⟶ ten f tensorUnit := r₂i f

/-- Test pentagonator source and target types align. -/
example (f g h i : M) : pentSrc f g h i ≅ pentTgt f g h i :=
  MonoidalBicategoryCells.pentagonator f g h i

/-- Test K5 left and right pastings have defeq type. -/
example (f g h i j : M) :
    k5Src f g h i j ⟶ k5Tgt f g h i j := k5Left f g h i j

example (f g h i j : M) :
    k5Src f g h i j ⟶ k5Tgt f g h i j := k5Right f g h i j

/-- Test unit axioms elaborate. -/
example (f g h : M) : unit₂Left f g h = unit₂Right f g h :=
  MonoidalBicategory.unit_left f g h

example (f g h : M) : unit₃Left f g h = unit₃Right f g h :=
  MonoidalBicategory.unit_right f g h

-- Axiom audit via #print axioms in REPL:
-- MonoidalBicategoryStruct.ten : [propext]
-- MonoidalBicategoryData.α₂ : [propext, Classical.choice, Quot.sound]
-- MonoidalBicategoryCells.pentagonator : [propext, Classical.choice, Quot.sound]
-- MonoidalBicategory.k5 : [propext, Classical.choice, Quot.sound]

end CategoryTheory
