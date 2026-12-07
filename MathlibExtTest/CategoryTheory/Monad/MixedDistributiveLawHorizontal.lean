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

/-! An auxiliary natural number is retained by the comparison functors, but can be dropped
by a compatible transformation. The ambient writer effect and environment are separate. -/

private def accumulatorChange (color : Bool → Bool) :
    writerEnvironmentLaw.BaseChange writerEnvironmentLaw writerFunctor where
  monadBaseChange :=
    { comparison :=
        { app _ := ↾fun p => (p.2.1, 2 * p.1, p.2.2)
          naturality _ _ _ := by ext p; rfl }
      unit_app _ := by ext p; rfl
      multiplication_app _ := by
        ext p
        rcases p with ⟨n, m, k, x⟩
        change (k, 2 * (n + m), x) = (k, 2 * n + 2 * m, x)
        rw [Nat.mul_add] }
  comonadBaseChange :=
    { comparison :=
        { app _ := ↾fun p => (color p.2.1, p.1, p.2.2)
          naturality _ _ _ := by ext p; rfl }
      counit_app _ := by ext p; rfl
      comultiplication_app _ := by ext p; rfl }
  law_app _ := by ext p; rfl

private def plainChange : writerEnvironmentLaw.BaseChange writerEnvironmentLaw (𝟭 Type) where
  monadBaseChange := doubleEffect
  comonadBaseChange := flipEnvironment
  law_app _ := by ext p; rfl

private def dropAccumulator : TwoCell (accumulatorChange Bool.not) plainChange where
  carrier :=
    { app _ := ↾Prod.snd
      naturality _ _ _ := by ext p; rfl }
  monad_app _ := by ext p; rfl
  comonad_app _ := by ext p; rfl

private def advanceAccumulator : TwoCell (accumulatorChange id) (accumulatorChange id) where
  carrier :=
    { app _ := ↾fun p => (p.1 + 1, p.2)
      naturality _ _ _ := by ext p; rfl }
  monad_app _ := by ext p; rfl
  comonad_app _ := by ext p; rfl

example : ¬ IsIso dropAccumulator.carrier := by
  intro h
  have injective := (mono_iff_injective (dropAccumulator.carrier.app (ℕ × Bool))).mp
    inferInstance
  have collision : dropAccumulator.carrier.app (ℕ × Bool) (11, 5, true) =
      dropAccumulator.carrier.app (ℕ × Bool) (23, 5, true) := rfl
  exact (by decide : (11 : ℕ) ≠ 23) (congrArg Prod.fst (injective collision))

example : advanceAccumulator.carrier ≠ 𝟙 writerFunctor := by
  intro h
  have step := congrArg (fun α : writerFunctor ⟶ writerFunctor ↦ α.app (ℕ × Bool) (7, 5, true)) h
  exact (by decide : (8 : ℕ) ≠ 7) (congrArg Prod.fst step)

private abbrev sourceComp := (accumulatorChange Bool.not).bialgebraLiftCompIso
  (accumulatorChange id)
private abbrev targetComp := plainChange.bialgebraLiftCompIso (accumulatorChange id)
private abbrev direct : (ℕ × ℕ × ℕ × Bool) ⟶ (ℕ × ℕ × Bool) :=
  ((dropAccumulator.hcomp advanceAccumulator).bialgebraLift.app coloredBialgebra).f.f
private abbrev successive : (ℕ × ℕ × ℕ × Bool) ⟶ (ℕ × ℕ × Bool) :=
  ((sourceComp.hom ≫ (dropAccumulator.bialgebraLift ◫ advanceAccumulator.bialgebraLift) ≫
    targetComp.inv).app coloredBialgebra).f.f

private theorem direct_apply (p : ℕ × ℕ × ℕ × Bool) :
    direct p = (p.1 + 1, p.2.2) := by
  change ((dropAccumulator.carrier ◫ advanceAccumulator.carrier).app _ :
    (ℕ × ℕ × ℕ × Bool) ⟶ (ℕ × ℕ × Bool)) p = _
  rw [NatTrans.hcomp_app]
  rfl

private theorem successive_apply (p : ℕ × ℕ × ℕ × Bool) :
    successive p = (p.1 + 1, p.2.2) := by
  simp only [successive, NatTrans.comp_app, NatTrans.hcomp_app]
  rfl

-- Changing the dropped coordinate has no effect; the retained coordinate advances.
example : direct (7, 11, 5, true) = (8, 5, true) ∧
    direct (7, 23, 5, true) = (8, 5, true) ∧ direct (8, 23, 9, false) = (9, 9, false) :=
  ⟨direct_apply _, direct_apply _, direct_apply _⟩

example : successive (7, 11, 5, true) = (8, 5, true) ∧
    successive (7, 23, 5, true) = (8, 5, true) ∧ successive (8, 23, 9, false) = (9, 9, false) :=
  ⟨successive_apply _, successive_apply _, successive_apply _⟩

private abbrev target := (plainChange.comp (accumulatorChange id)).bialgebraLift.obj
  coloredBialgebra
private abbrev iteratedTarget := (plainChange.bialgebraLift ⋙
  (accumulatorChange id).bialgebraLift).obj coloredBialgebra

-- Both writer comparisons act on the external input `3`, not on either accumulator.
example : target.A.a (3, direct (7, 11, 5, true)) = (8, 17, true) := by
  rw [direct_apply]
  rfl

example : (targetComp.inv.app coloredBialgebra).f.f
    (iteratedTarget.A.a
      (3, (targetComp.hom.app coloredBialgebra).f.f (successive (7, 11, 5, true)))) =
    (8, 17, true) := by
  rw [successive_apply]
  rfl

-- The environment is still read from the original color and flips exactly once.
example : target.a.f (direct (7, 11, 5, true)) = (false, 8, 5, true) ∧
    target.a.f (direct (8, 23, 9, false)) = (true, 9, 9, false) := by
  simp only [direct_apply]
  exact ⟨rfl, rfl⟩

example : ∀ (env : Bool) (n m k : ℕ),
    (environmentComonad.map (targetComp.inv.app coloredBialgebra).f.f)
      (iteratedTarget.a.f
        ((targetComp.hom.app coloredBialgebra).f.f (successive (n, m, k, env)))) =
      (!env, n + 1, k, env) := by
  intro env n m k
  rw [successive_apply]
  rfl

end MathlibExtTest.CategoryTheory.Monad.MixedDistributiveLawHorizontal
