/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWordCoverComposition
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFacetReconstruction
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
The outer selector omits one of five labels. Inside each outer block the inner selector
omits one of four positions and repeats its first retained position. The local tuples
satisfy cubic equations, with distinct nonzero quadratic words in the reconstruction.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleWordCoverCompositionTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 512
private abbrev T := 𝟙_ Type
private abbrev D (m : ℕ) := higherInfinitesimalsTuple R 2 m
private abbrev outer (i : Fin 5) : Fin 4 → Fin 5 := i.succAbove
private def duplicateFirst : Fin 4 → Fin 3 := Fin.cases 0 id
private abbrev inner (_ : Fin 5) (j : Fin 4) : Fin 4 → Fin 4 := j.succAbove ∘ duplicateFirst
private abbrev Flat := Σ _ : Fin 5, Fin 4
private abbrev composite (p : Flat) : Fin 4 → Fin 5 := outer p.1 ∘ inner p.1 p.2

private theorem outerCover : CoversWords 2 outer := omittedOne_coversWords (by decide)

private theorem innerCover (i : Fin 5) : CoversWords 2 (inner i) := by
  intro word
  obtain ⟨j, localWord, hj⟩ := omittedOne_coversWords (m := 3) (k := 2) (by decide) word
  refine ⟨j, fun t ↦ (localWord t).succ, fun t ↦ ?_⟩
  change j.succAbove (duplicateFirst (localWord t).succ) = word t
  simpa only [duplicateFirst, Fin.cases_succ, id_eq] using hj t

private def values : Fin 5 → R := ![8, 16, 24, 32, 40]

private theorem cubic : ∀ i j l, values i * values j * values l = 0 := by decide

private def member (p : Flat) : T ⟶ D 4 :=
  lift R 2 4 (fun a ↦ ↾fun _ ↦ values (composite p a)) (by
    intro word
    rw [Fin.prod_univ_three]
    exact ConcreteCategory.hom_ext _ _ (fun _ ↦ cubic (composite p (word 0))
      (composite p (word 1)) (composite p (word 2))))

private theorem member_coord (p : Flat) (a : Fin 4) :
    member p ≫ coord R 2 4 a = (↾fun _ ↦ values (composite p a)) :=
  lift_coord R 2 4 _ _ _

private theorem agrees : CoordinateCompatible R 2 composite member := by
  intro p q a b h
  rw [member_coord, member_coord, h]

private abbrev oneStep :=
  reconstructFromCover R 2 composite (CoversWords.comp outerCover innerCover) member agrees

private abbrev inside (i : Fin 5) := reconstructFromCover R 2 (inner i)
  (innerCover i) (fun j ↦ member ⟨i, j⟩) (CoordinateCompatible.withinBlock R agrees i)

private abbrev twoSteps := reconstructFromCover R 2 outer outerCover inside
  (CoordinateCompatible.reconstructBlocks R innerCover agrees)

private theorem read_lift {L : Type} {arity : L → ℕ} {m : ℕ}
    (selectLabel : ∀ a, Fin (arity a) → Fin m) (cover : CoversWords 2 selectLabel)
    (family : ∀ a, T ⟶ D (arity a)) (agree : CoordinateCompatible R 2 selectLabel family)
    (value : Fin m → R)
    (read : ∀ a b, family a ≫ coord R 2 (arity a) b =
      (↾fun _ ↦ value (selectLabel a b))) (q : Fin m) :
    reconstructFromCover R 2 selectLabel cover family agree ≫ coord R 2 m q =
      (↾fun _ ↦ value q) := by
  unfold reconstructFromCover
  rw [lift_coord]
  unfold gluedCoord
  dsimp only
  rw [read, (label_covered cover q).choose_spec.choose_spec]

private theorem oneStep_read (q : Fin 5) :
    oneStep ≫ coord R 2 5 q = (↾fun _ ↦ values q) :=
  read_lift composite (CoversWords.comp outerCover innerCover) member agrees values member_coord q

private theorem inside_read (i : Fin 5) (a : Fin 4) :
    inside i ≫ coord R 2 4 a = (↾fun _ ↦ values (outer i a)) :=
  read_lift (inner i) (innerCover i) (fun j ↦ member ⟨i, j⟩)
    (CoordinateCompatible.withinBlock R agrees i)
    (values ∘ outer i) (fun j b ↦ member_coord ⟨i, j⟩ b) a

private theorem twoSteps_read (q : Fin 5) :
    twoSteps ≫ coord R 2 5 q = (↾fun _ ↦ values q) :=
  read_lift outer outerCover inside (CoordinateCompatible.reconstructBlocks R innerCover agrees)
    values inside_read q

example : (member ⟨4, 3⟩ ≫ coord R 2 4 0) PUnit.unit = 8 ∧
    (member ⟨4, 3⟩ ≫ coord R 2 4 1) PUnit.unit = 8 := by
  rw [member_coord, member_coord]
  decide

example : ((inside 4 ≫ coord R 2 4 0) PUnit.unit) *
      ((inside 4 ≫ coord R 2 4 2) PUnit.unit) = 192 := by
  rw [inside_read, inside_read]
  decide

private def mixed (point : T ⟶ D 5) (i j : Fin 5) : R :=
  (point ≫ coord R 2 5 i) PUnit.unit * (point ≫ coord R 2 5 j) PUnit.unit

example : mixed oneStep 0 1 = 128 ∧ mixed oneStep 0 2 = 192 := by
  simp only [mixed, oneStep_read]
  decide

example : mixed twoSteps 0 1 = 128 ∧ mixed twoSteps 0 2 = 192 := by
  simp only [mixed, twoSteps_read]
  decide

example : oneStep = twoSteps := reconstructFromCover_comp R innerCover outerCover agrees

end HigherTupleWordCoverCompositionTests
