/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SingularHomology.RelativePathClass
import Mathlib.Tactic

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology MarkedHomology
private abbrev Z := AddCommGrpCat.of ℤ
private abbrev R (n : ℕ) := relativeSingularHomologyFunctor.{0} AddCommGrpCat.{0} Z n
private abbrev P {X : Type} [TopologicalSpace X] (A : Set X) :=
  TopPair.ofSubset (X := TopCat.of X) A

-- A path and a return path form a relative cycle with zero connecting boundary.
example {X : Type} [TopologicalSpace X] {A : Set X} {a b : A} (p : Path a.val b.val)
    (q : Path b.val a.val) : (relativeSingularBoundary AddCommGrpCat Z 0).app (P A)
      (connector p + connector q) = 0 := by
  rw [map_add, connector_boundary, connector_boundary]; abel

-- A constant ambient map need not fix either mark, but maps their connector to the constant one.
example {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (y : B) {a b : A} (p : Path a.val b.val) :
    let f : P A ⟶ P B := TopPair.ofHom (TopCat.const y.val) (TopCat.const y) (by ext; rfl)
    (R 1).map f (connector p) = connector (a := y) (b := y) (Path.refl y.val) := by
  intro f; exact connector_map f p (Path.refl y.val) (fun _ ↦ rfl)

end
