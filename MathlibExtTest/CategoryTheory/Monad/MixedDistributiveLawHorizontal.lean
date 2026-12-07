/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Monad.MixedDistributiveLawHorizontal
import MathlibExtTest.CategoryTheory.Monad.WriterEnvironmentFixture

namespace MathlibExtTest.CategoryTheory.Monad.MixedDistributiveLawHorizontal

open _root_.CategoryTheory WriterEnvironmentFixture

private def tagged : Type ⥤ Type where
  obj X := X × Fin 3
  map f := ↾fun p => (f p.1, p.2)

private def taggedChange : writerEnvironmentLaw.BaseChange writerEnvironmentLaw tagged where
  monadBaseChange :=
    { comparison :=
        { app _ := ↾fun p => ((2 * p.1, p.2.1), p.2.2)
          naturality _ _ _ := by ext p; rfl }
      unit_app _ := by ext p; rfl
      multiplication_app _ := by
        ext p
        rcases p with ⟨n, m, x, i⟩
        change ((2 * (n + m), x), i) = ((2 * n + 2 * m, x), i)
        rw [Nat.mul_add] }
  comonadBaseChange :=
    { comparison :=
        { app _ := ↾fun p => (!p.1.1, p.1.2, p.2)
          naturality _ _ _ := by ext p; rfl }
      counit_app _ := by ext p; rfl
      comultiplication_app _ := by ext p; rfl }
  law_app _ := by ext p; rfl

open MixedDistributiveLaw.BaseChange

private def retag (step : Fin 3 → Fin 3) : TwoCell taggedChange taggedChange where
  carrier :=
    { app _ := ↾fun p => (p.1, step p.2)
      naturality _ _ _ := by ext p; rfl }
  monad_app _ := by ext p; rfl
  comonad_app _ := by ext p; rfl

private def first : TwoCell taggedChange taggedChange :=
  retag fun i => if i = 0 then 1 else if i = 1 then 0 else i

private def second : TwoCell taggedChange taggedChange :=
  retag fun i => if i = 1 then 2 else if i = 2 then 1 else i

-- On one tag the actual lifted transpositions do not commute.
example : ((first.bialgebraLift.app coloredBialgebra ≫
    second.bialgebraLift.app coloredBialgebra).f.f) ((5, true), 0) = ((5, true), 2) := by
  rfl

example : ((second.bialgebraLift.app coloredBialgebra ≫
    first.bialgebraLift.app coloredBialgebra).f.f) ((5, true), 0) = ((5, true), 1) := by
  rfl

-- A single tagged lift flips the environment without changing the payload or tag.
example : (taggedChange.bialgebraLift.obj coloredBialgebra).a.f ((5, true), 0) =
    (false, ((5, true), 0)) := by
  rfl

-- The composite transport doubles the writer effect twice and flips the environment twice.
example : ((taggedChange.comp taggedChange).bialgebraLift.obj coloredBialgebra).A.a
    (3, (((5, true), 0), 1)) = (((17, true), 0), 1) := by
  rfl

example : ((taggedChange.bialgebraLift ⋙ taggedChange.bialgebraLift).obj coloredBialgebra).a.f
    (((5, true), 0), 1) = (true, (((5, true), 0), 1)) := by
  rfl

example : ((first.hcomp second).bialgebraLift.app coloredBialgebra).f.f
    (((5, true), 0), 1) = (((5, true), 1), 2) := by
  change ((first.carrier ◫ second.carrier).app _ :
     ((ℕ × Bool) × Fin 3) × Fin 3 ⟶ ((ℕ × Bool) × Fin 3) × Fin 3)
        (((5, true), 0), 1) = (((5, true), 1), 2)
  rw [NatTrans.hcomp_app]
  rfl

example : ((second.hcomp first).bialgebraLift.app coloredBialgebra).f.f
    (((5, true), 0), 1) = (((5, true), 0), 0) := by
  change ((second.carrier ◫ first.carrier).app _ :
    ((ℕ × Bool) × Fin 3) × Fin 3 ⟶ ((ℕ × Bool) × Fin 3) × Fin 3)
        (((5, true), 0), 1) = (((5, true), 0), 0)
  rw [NatTrans.hcomp_app]
  rfl

private abbrev compositor := taggedChange.bialgebraLiftCompIso taggedChange

-- On the same tagged input, direct transport and passage through the compositor each flip
-- the environment twice while retaining both tags.
example : ((taggedChange.comp taggedChange).bialgebraLift.obj coloredBialgebra).a.f
    (((5, true), 0), 1) = (true, (((5, true), 0), 1)) := by
  rfl

example : (environmentComonad.map (compositor.inv.app coloredBialgebra).f.f)
    (((taggedChange.bialgebraLift ⋙ taggedChange.bialgebraLift).obj coloredBialgebra).a.f
      ((compositor.hom.app coloredBialgebra).f.f (((5, true), 0), 1))) =
    (true, (((5, true), 0), 1)) := by
  rfl

example : ((compositor.hom ≫ (first.bialgebraLift ◫ second.bialgebraLift) ≫
    compositor.inv).app coloredBialgebra).f.f (((5, true), 0), 1) = (((5, true), 1), 2) := by
  simp only [NatTrans.comp_app, NatTrans.hcomp_app]
  rfl

example : (first.hcomp second).bialgebraLift =
    compositor.hom ≫ (first.bialgebraLift ◫ second.bialgebraLift) ≫ compositor.inv :=
  first.bialgebraLift_hcomp second

end MathlibExtTest.CategoryTheory.Monad.MixedDistributiveLawHorizontal
