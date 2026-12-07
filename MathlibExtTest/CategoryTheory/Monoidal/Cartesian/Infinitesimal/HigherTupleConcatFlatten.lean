/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleConcatFlatten
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Flattening two groups of higher tuples

In `ZMod 64`, the first group contains an order-one singleton and an order-two pair;
the second contains a different order-one singleton. The independent readings on both
paths distinguish the inner block and position as well as the outer group.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleConcatFlattenTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 64
private abbrev T := 𝟙_ Type
private abbrev I (b : Fin 2) := Fin (if b = 0 then 2 else 1)
private abbrev size (b : Fin 2) (a : I b) : ℕ := if b = 0 ∧ a.val = 1 then 2 else 1
private abbrev order := size
private abbrev m (b : Fin 2) : ℕ := if b = 0 then 3 else 1
private abbrev orders (b : Fin 2) := ∑ a, order b a
private abbrev FlatOrder (p : Σ b, I b) := order p.1 p.2
private abbrev FlatSize (p : Σ b, I b) := size p.1 p.2
private abbrev Parts (b : Fin 2) (a : I b) := higherInfinitesimalsTuple R (order b a) (size b a)
private abbrev Group (b : Fin 2) := higherInfinitesimalsTuple R (orders b) (m b)
private abbrev Nested := ∏ᶜ fun b ↦ ∏ᶜ Parts b
private abbrev total := ∑ b, orders b
private abbrev flatTotal := ∑ p, FlatOrder p

private def value (b : Fin 2) (a : I b) (j : Fin (size b a)) : R :=
  if b = 0 then if a.val = 0 then 8 else if j.val = 0 then 4 else 12 else 24

private def entry (b : Fin 2) (a : I b) (j : Fin (size b a)) : T ⟶ R := ↾fun _ ↦ value b a j

private theorem words (b : Fin 2) (a : I b) (w : Fin (order b a + 1) → Fin (size b a)) :
    (∏ j, entry b a (w j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro p
  fin_cases b
  · change Fin 2 at a
    fin_cases a
    · change (∏ j : Fin 2, entry 0 ⟨0, by decide⟩ (w j)) p = _
      rw [Fin.prod_univ_two]
      exact (by decide : (8 : R) * 8 = 0)
    · change (∏ j : Fin 3, entry 0 ⟨1, by decide⟩ (w j)) p = _
      rw [Fin.prod_univ_three]
      have hc : ∀ i j l : Fin 2, ((if i.val = 0 then 4 else 12) : R) *
          (if j.val = 0 then 4 else 12) * (if l.val = 0 then 4 else 12) = 0 := by decide
      exact hc (w 0) (w 1) (w 2)
  · change (∏ j : Fin 2, entry 1 a (w j)) p = _
    rw [Fin.prod_univ_two]
    exact (by decide : (24 : R) * 24 = 0)

private def point (b : Fin 2) (a : I b) : T ⟶ Parts b a :=
  higherInfinitesimalsTuple.lift R (order b a) (size b a) (entry b a) (words b a)

private def inputs : T ⟶ Nested := Pi.lift (fun b ↦ Pi.lift (point b))

private theorem inner_size (b : Fin 2) : (∑ a : I b, size b a) = m b := by
  fin_cases b
  · change (∑ a : Fin 2, size 0 a) = 3
    rw [Fin.sum_univ_two]
    rfl
  · change (∑ a : Fin 1, size 1 a) = 1
    rw [Fin.sum_univ_one]
    rfl

private def inner (b : Fin 2) : (Σ a : I b, Fin (size b a)) ≃ Fin (m b) :=
  finSigmaFinEquiv.trans (finCongr (inner_size b))

private theorem outer_size : (∑ b, m b) = 4 := by rw [Fin.sum_univ_two]; rfl

private def outer : (Σ b, Fin (m b)) ≃ Fin 4 := finSigmaFinEquiv.trans (finCongr outer_size)

private def flattened : (Σ p : Σ b, I b, Fin (FlatSize p)) ≃ Fin 4 :=
  (Equiv.sigmaAssoc (fun b a ↦ Fin (size b a))).trans
    ((Equiv.sigmaCongrRight inner).trans outer)

private def groupMaps (b : Fin 2) : (∏ᶜ Parts b) ⟶ Group b :=
  concatIndexed R (order b) (size b) (inner b)

private def nestedOut : Nested ⟶ higherInfinitesimalsTuple R total 4 :=
  Limits.Pi.map groupMaps ≫ concatIndexed R orders m outer

private def flatOut : Nested ⟶ higherInfinitesimalsTuple R flatTotal 4 :=
  (piPiIso I Parts).hom ≫ concatIndexed R FlatOrder FlatSize flattened

private def label (b : Fin 2) (a : I b) (j : Fin (size b a)) : Fin 4 :=
  outer ⟨b, inner b ⟨a, j⟩⟩

private theorem read_nested (b : Fin 2) (a : I b) (j : Fin (size b a)) :
    (inputs ≫ nestedOut ≫ coord R total 4 (label b a j)) PUnit.unit = value b a j := by
  unfold nestedOut label groupMaps inputs
  simp only [Category.assoc, concatIndexed_coord, Pi.map_π_assoc, Pi.lift_comp_π_assoc]
  rw [point, lift_coord]
  rfl

private theorem read_flat (b : Fin 2) (a : I b) (j : Fin (size b a)) :
    (inputs ≫ flatOut ≫ coord R flatTotal 4 (label b a j)) PUnit.unit = value b a j := by
  unfold flatOut inputs
  change (Pi.lift _ ≫ (piPiIso I Parts).hom ≫ concatIndexed R FlatOrder FlatSize flattened ≫
    coord R flatTotal 4 (flattened ⟨⟨b, a⟩, j⟩)) PUnit.unit = _
  simp only [concatIndexed_coord, piPiIso, Pi.lift_comp_π_assoc, Category.assoc]
  rw [point, lift_coord]
  rfl

private abbrev firstBlock : I 0 := ⟨0, by decide⟩
private abbrev secondBlock : I 0 := ⟨1, by decide⟩
private abbrev lastBlock : I 1 := ⟨0, by decide⟩
private abbrev firstCoord : Fin (size 0 firstBlock) := ⟨0, by decide⟩
private abbrev secondCoord : Fin (size 0 secondBlock) := ⟨1, by decide⟩
private abbrev lastCoord : Fin (size 1 lastBlock) := ⟨0, by decide⟩

example :
    (inputs ≫ nestedOut ≫ coord R total 4 (label 0 firstBlock firstCoord)) PUnit.unit = 8 ∧
    (inputs ≫ nestedOut ≫ coord R total 4 (label 0 secondBlock secondCoord)) PUnit.unit = 12 ∧
    (inputs ≫ nestedOut ≫ coord R total 4 (label 1 lastBlock lastCoord)) PUnit.unit = 24 :=
  ⟨read_nested 0 firstBlock firstCoord, read_nested 0 secondBlock secondCoord,
    read_nested 1 lastBlock lastCoord⟩

example :
    (inputs ≫ flatOut ≫ coord R flatTotal 4 (label 0 firstBlock firstCoord)) PUnit.unit = 8 ∧
    (inputs ≫ flatOut ≫ coord R flatTotal 4 (label 0 secondBlock secondCoord)) PUnit.unit = 12 ∧
    (inputs ≫ flatOut ≫ coord R flatTotal 4 (label 1 lastBlock lastCoord)) PUnit.unit = 24 :=
  ⟨read_flat 0 firstBlock firstCoord, read_flat 0 secondBlock secondCoord,
    read_flat 1 lastBlock lastCoord⟩

private def orderTransport : higherInfinitesimalsTuple R total 4 ⟶
    higherInfinitesimalsTuple R flatTotal 4 := eqToHom (by rfl)

example :
    (inputs ≫ nestedOut ≫ orderTransport ≫
      coord R flatTotal 4 (label 0 secondBlock secondCoord)) PUnit.unit = 12 := by
  have h : orderTransport ≫ coord R flatTotal 4 (label 0 secondBlock secondCoord) =
      coord R total 4 (label 0 secondBlock secondCoord) := Category.id_comp _
  rw [h]
  exact read_nested 0 secondBlock secondCoord

example : nestedOut ≫ orderTransport = flatOut := by
  unfold nestedOut flatOut groupMaps flattened orderTransport
  rw [Category.assoc]
  exact concatIndexed_flatten R order size m inner outer

end HigherTupleConcatFlattenTest
