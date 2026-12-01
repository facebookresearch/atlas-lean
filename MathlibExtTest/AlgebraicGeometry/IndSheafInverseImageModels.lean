/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IndSheafInverseImageModels
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-! # Tests of the actual Ind inverse-image source -/

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels
open MathlibExt.AlgebraicGeometry.IndSheafInverseImageModels
open WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests

-- At a representable, the identity arrow is terminal in the indexing category. Its cocone
-- has the prescribed generator value as its vertex, independently of the source theorem.
example (k : Type) [Field k] {X Y : TopCat.{0}} (f : X ⟶ Y) (S : OrdinaryIndSource k X) :
    ∀ A, ∃ c : Cocone (CostructuredArrow.proj Ind.yoneda (Ind.yoneda.obj A) ⋙
      inverseImageGenerators k f S),
      c.pt = (inverseImageGenerators k f S).obj A ∧ Nonempty (IsColimit c) := by
  intro A
  exact ⟨coconeOfDiagramTerminal CostructuredArrow.mkIdTerminal _, rfl,
    ⟨colimitOfDiagramTerminal CostructuredArrow.mkIdTerminal _⟩⟩

-- The public provider gives the Kan extension of the actual generator functor.
example (k : Type) [Field k] {X Y : TopCat.{0}} (f : X ⟶ Y) (S : OrdinaryIndSource k X) :
    Ind.yoneda.HasLeftKanExtension (inverseImageGenerators k f S) :=
  (actual_ind_inverse_image_source k X Y f S).hasKan
