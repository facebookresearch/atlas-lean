/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleConcatEnumeration
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleConcatIndexed
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# An enumeration that moves labels across unequal blocks

The blocks have arities and orders `1`, `2`, and `1`. In the original enumeration the
coordinates are `(8, 4, 12, 24)` in `ZMod 64`. The second enumeration moves labels across
blocks to give `(12, 24, 8, 4)`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleConcatEnumerationTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 64
private abbrev T := 𝟙_ Type
private abbrev size : Fin 3 → ℕ := ![1, 2, 1]
private abbrev order := size
private abbrev total := ∑ b, order b
private abbrev D := higherInfinitesimalsTuple R total 4
private abbrev Block (b : Fin 3) := higherInfinitesimalsTuple R (order b) (size b)
private abbrev Label := Σ b, Fin (size b)

private def value (b : Fin 3) (j : Fin (size b)) : R :=
  ![8, if j.val = 0 then 4 else 12, 24] b

private def entry (b : Fin 3) (j : Fin (size b)) : T ⟶ R := ↾fun _ ↦ value b j

private theorem blockWords (b : Fin 3) (w : Fin (order b + 1) → Fin (size b)) :
    (∏ j, entry b (w j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro p
  fin_cases b
  · change (∏ j : Fin 2, entry 0 (w j)) p = _
    rw [Fin.prod_univ_two]
    exact (by decide : (8 : R) * 8 = 0)
  · change (∏ j : Fin 3, entry 1 (w j)) p = _
    rw [Fin.prod_univ_three]
    have h : ∀ i j l : Fin 2, ((if i.val = 0 then 4 else 12) : R) *
        (if j.val = 0 then 4 else 12) * (if l.val = 0 then 4 else 12) = 0 := by decide
    exact h (w 0) (w 1) (w 2)
  · change (∏ j : Fin 2, entry 2 (w j)) p = _
    rw [Fin.prod_univ_two]
    exact (by decide : (24 : R) * 24 = 0)

private def blockPoint (b : Fin 3) : T ⟶ Block b :=
  higherInfinitesimalsTuple.lift R (order b) (size b) (entry b) (blockWords b)

private theorem total_size : (∑ b, size b) = 4 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_two]
  rfl

private def first : Label ≃ Fin 4 := finSigmaFinEquiv.trans (finCongr total_size)
private def permutation : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
private def second : Label ≃ Fin 4 := first.trans permutation

private def assembled (e : Label ≃ Fin 4) : T ⟶ D :=
  Pi.lift blockPoint ≫ concatIndexed R order size e

private def selected : T ⟶ D :=
  assembled first ≫ select R total (fun i ↦ first (second.symm i))

private def read (p : T ⟶ D) (i : Fin 4) : R := (p ≫ coord R total 4 i) PUnit.unit

private theorem read_assembled (e : Label ≃ Fin 4) (label : Label) :
    read (assembled e) (e label) = value label.1 label.2 := by
  unfold read assembled concatIndexed
  rw [Category.assoc, lift_coord]
  let get (l : Label) : R := (Pi.lift blockPoint ≫ Pi.π Block l.1 ≫
    coord R (order l.1) (size l.1) l.2) PUnit.unit
  change get (e.symm (e label)) = _
  rw [e.symm_apply_apply]
  unfold get
  rw [Pi.lift_comp_π_assoc, blockPoint, lift_coord]
  rfl

private theorem read_selected (label : Label) :
    read selected (second label) = value label.1 label.2 := by
  unfold read selected
  rw [Category.assoc, select_coord, Equiv.symm_apply_apply]
  exact read_assembled first label

private abbrev a : Label := ⟨0, ⟨0, by decide⟩⟩
private abbrev b : Label := ⟨1, ⟨0, by decide⟩⟩
private abbrev c : Label := ⟨1, ⟨1, by decide⟩⟩
private abbrev d : Label := ⟨2, ⟨0, by decide⟩⟩

private theorem first_val (l : Label) : (first l).val =
    (∑ i : Fin l.1, size (Fin.castLE l.1.2.le i)) + l.2.val :=
  finSigmaFinEquiv_apply l

private theorem first_a : first a = 0 := by apply Fin.ext; rw [first_val]; decide
private theorem first_b : first b = 1 := by apply Fin.ext; rw [first_val]; decide
private theorem first_c : first c = 2 := by apply Fin.ext; rw [first_val]; decide
private theorem first_d : first d = 3 := by apply Fin.ext; rw [first_val]; decide
private theorem second_a : second a = 2 := by unfold second; rw [Equiv.trans_apply, first_a]; decide
private theorem second_b : second b = 3 := by unfold second; rw [Equiv.trans_apply, first_b]; decide
private theorem second_c : second c = 0 := by unfold second; rw [Equiv.trans_apply, first_c]; decide
private theorem second_d : second d = 1 := by unfold second; rw [Equiv.trans_apply, first_d]; decide

example : read (assembled first) 0 = 8 ∧ read (assembled first) 1 = 4 ∧
    read (assembled first) 2 = 12 ∧ read (assembled first) 3 = 24 := by
  rw [← first_a, ← first_b, ← first_c, ← first_d]
  exact ⟨read_assembled first a, read_assembled first b,
    read_assembled first c, read_assembled first d⟩

example : read (assembled second) 0 = 12 ∧ read (assembled second) 1 = 24 ∧
    read (assembled second) 2 = 8 ∧ read (assembled second) 3 = 4 := by
  rw [← second_c, ← second_d, ← second_a, ← second_b]
  exact ⟨read_assembled second c, read_assembled second d,
    read_assembled second a, read_assembled second b⟩

example : read selected 0 = 12 ∧ read selected 1 = 24 ∧ read selected 2 = 8 ∧
    read selected 3 = 4 := by
  rw [← second_c, ← second_d, ← second_a, ← second_b]
  exact ⟨read_selected c, read_selected d, read_selected a, read_selected b⟩

example : selected = assembled second := by
  unfold selected assembled
  rw [Category.assoc, concatIndexed_select_enumeration]

private def rotation : Equiv.Perm (Fin 4) := (Equiv.swap 0 1).trans (Equiv.swap 1 3)
private def rotated : Label ≃ Fin 4 := first.trans rotation

example : read (assembled rotated) 0 = 4 ∧
    read (assembled first ≫ select R total (fun i ↦ first (rotated.symm i))) 0 = 4 ∧
    read (assembled first ≫ select R total (fun i ↦ rotated (first.symm i))) 0 = 24 := by
  have hb : rotated b = 0 := by unfold rotated; rw [Equiv.trans_apply, first_b]; decide
  have hback : rotated.symm 0 = b := by rw [← hb, Equiv.symm_apply_apply]
  have hwrong : rotated (first.symm 0) = first d := by
    unfold rotated
    rw [Equiv.trans_apply, Equiv.apply_symm_apply, first_d]
    decide
  refine ⟨?_, ?_, ?_⟩
  · rw [← hb]
    exact read_assembled rotated b
  · unfold read
    rw [Category.assoc, select_coord]
    change read (assembled first) (first (rotated.symm 0)) = 4
    rw [hback]
    exact read_assembled first b
  · unfold read
    rw [Category.assoc, select_coord]
    change read (assembled first) (rotated (first.symm 0)) = 24
    rw [hwrong]
    exact read_assembled first d

end HigherTupleConcatEnumerationTest
