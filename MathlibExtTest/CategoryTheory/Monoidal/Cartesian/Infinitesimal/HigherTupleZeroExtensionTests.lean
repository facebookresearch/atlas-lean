/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleZeroExtension
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-! Zero extension of the asymmetric pair `(2,6)` over `ZMod 8`. -/

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

noncomputable section

namespace HigherTupleZeroExtensionTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 8
private abbrev D (n : ℕ) := higherInfinitesimalsTuple R 2 n
private abbrev T := 𝟙_ Type

private def label (i : Fin 2) : Fin 3 := if i = 0 then 2 else 0
private def e : Fin 2 ↪ Fin 3 := ⟨label, by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩

private theorem omitted : (1 : Fin 3) ∉ Set.range e := by
  rintro ⟨i, hi⟩
  fin_cases i <;> contradiction

private def values (i : Fin 2) : R := if i = 0 then 2 else 6
private def coordinates (i : Fin 2) : T ⟶ R := ↾fun _ ↦ values i

private theorem equations (word : Fin 3 → Fin 2) : (∏ j, coordinates (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  rw [Fin.prod_univ_three]
  change values (word 0) * values (word 1) * values (word 2) = 0
  have cases₂ (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases cases₂ (word 0) with h₀ | h₀ <;> rcases cases₂ (word 1) with h₁ | h₁ <;>
    rcases cases₂ (word 2) with h₂ | h₂ <;> rw [h₀, h₁, h₂] <;> decide

private def point : T ⟶ D 2 := lift R 2 2 coordinates equations
private abbrev extended := point ≫ zeroExtend R 2 e
private abbrev selected := extended ≫ select R 2 e
private def read {n : ℕ} (z : T ⟶ D n) (i : Fin n) : R := (z ≫ coord R 2 n i) PUnit.unit

-- Read the equalizer lift itself, before using any zero-extension or retraction law.
private theorem read_extended (i : Fin 3) :
    read extended i = Function.extend e values (fun _ ↦ 0) i := by
  have h : zeroExtend R 2 e ≫ coord R 2 3 i =
      Function.extend e (coord R 2 2) (fun _ ↦ 0) i := by
    unfold zeroExtend
    rw [lift_coord]
  unfold read
  rw [Category.assoc, h]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    rw [e.injective.extend_apply, e.injective.extend_apply]
    unfold point
    rw [lift_coord]
    rfl
  · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi,
      AddMonObj.comp_zero]
    rfl

private theorem extended_zero : read extended 0 = 6 := by
  rw [read_extended, show (0 : Fin 3) = e 1 from rfl, e.injective.extend_apply]
  rfl

private theorem extended_one : read extended 1 = 0 := by
  rw [read_extended, Function.extend_apply' _ _ _ omitted]

private theorem extended_two : read extended 2 = 2 := by
  rw [read_extended, show (2 : Fin 3) = e 0 from rfl, e.injective.extend_apply]
  rfl

example : read extended 0 = 6 ∧ read extended 1 = 0 ∧ read extended 2 = 2 :=
  ⟨extended_zero, extended_one, extended_two⟩

example : read selected 0 = 2 ∧ read selected 1 = 6 := by
  have h (i : Fin 2) : read selected i = read extended (e i) := by
    unfold read
    rw [Category.assoc, select_coord]
  exact ⟨(h 0).trans extended_two, (h 1).trans extended_zero⟩

-- The evaluated native words use both the included and the omitted coordinates.
private def wordRead (word : Fin 3 → Fin 3) : R :=
  (∏ j, extended ≫ coord R 2 3 (word j)) PUnit.unit

private theorem wordRead_eval (word : Fin 3 → Fin 3) :
    wordRead word = read extended (word 0) * read extended (word 1) * read extended (word 2) := by
  unfold wordRead
  rw [Fin.prod_univ_three]
  rfl

example : wordRead (fun j ↦ if j = 2 then 0 else 2) = 0 ∧
    wordRead (fun j ↦ if j = 1 then 1 else 0) = 0 := by
  constructor
  · rw [wordRead_eval]
    change read extended 2 * read extended 2 * read extended 0 = 0
    rw [extended_two, extended_zero]
    decide
  · rw [wordRead_eval]
    change read extended 0 * read extended 1 * read extended 0 = 0
    rw [extended_zero, extended_one]
    decide

example : read extended 2 * read extended 0 = 4 := by
  rw [extended_two, extended_zero]
  decide

private def another (i : Fin 3) : T ⟶ R := ↾fun _ ↦ if i = 1 then 2 else 0
private theorem another_equations (word : Fin 3 → Fin 3) : (∏ j, another (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  rw [Fin.prod_univ_three]
  change (if word 0 = 1 then (2 : R) else 0) * (if word 1 = 1 then 2 else 0) *
    (if word 2 = 1 then 2 else 0) = 0
  split_ifs <;> decide

private def outside : T ⟶ D 3 := lift R 2 3 another another_equations

example (value : D 3) : value ∈ Set.range (zeroExtend R 2 e) ↔
    ∀ j : Fin 3, j ∉ Set.range e → coord R 2 3 j value = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ j hj
    exact ConcreteCategory.congr_hom (zeroExtend_coord_omitted R 2 e j hj) x
  · intro h
    let z : T ⟶ D 3 := ↾fun _ ↦ value
    have hz : ∀ j : Fin 3, j ∉ Set.range e → z ≫ coord R 2 3 j = 0 := by
      intro j hj
      exact ConcreteCategory.hom_ext _ _ (fun _ ↦ h j hj)
    obtain ⟨x, hx⟩ := (mem_range_zeroExtend_iff R 2 e z).2 hz
    exact ⟨x PUnit.unit, ConcreteCategory.congr_hom hx PUnit.unit⟩

-- The actual Type map misses this point: its omitted coordinate reads 2 instead of 0.
example : outside PUnit.unit ∉ Set.range (zeroExtend R 2 e) := by
  rintro ⟨z, hz⟩
  have h₀ : zeroExtend R 2 e ≫ coord R 2 3 1 = 0 := by
    unfold zeroExtend
    rw [lift_coord]
    exact Function.extend_apply' _ _ _ omitted
  have h₂ : coord R 2 3 1 (outside PUnit.unit) = 2 := by
    have h : outside ≫ coord R 2 3 1 = another 1 := by
      unfold outside
      rw [lift_coord]
    exact ConcreteCategory.congr_hom h PUnit.unit
  have h := ConcreteCategory.congr_hom h₀ z
  change coord R 2 3 1 (zeroExtend R 2 e z) = 0 at h
  rw [hz, h₂] at h
  exact (by decide : (2 : R) ≠ 0) h

example : ¬ ∃ z : T ⟶ D 2, z ≫ zeroExtend R 2 e = outside := by
  intro h
  have hx := (mem_range_zeroExtend_iff R 2 e outside).mp h 1 omitted
  unfold outside at hx
  rw [lift_coord] at hx
  have hval := ConcreteCategory.congr_hom hx PUnit.unit
  exact (by decide : (2 : R) ≠ 0) hval

private def emptyEmbedding : Fin 0 ↪ Fin 3 := ⟨Fin.elim0, fun {i} ↦ Fin.elim0 i⟩
private def emptyPoint : T ⟶ D 0 := lift R 2 0 (fun i ↦ Fin.elim0 i)
  (fun word ↦ Fin.elim0 (word 0))

-- For the empty source, the actual lift reads zero at every target coordinate.
example (i : Fin 3) : read (emptyPoint ≫ zeroExtend R 2 emptyEmbedding) i = 0 := by
  have h : zeroExtend R 2 emptyEmbedding ≫ coord R 2 3 i = 0 := by
    unfold zeroExtend
    rw [lift_coord]
    exact Function.extend_apply' _ _ _ (fun ⟨j, _⟩ ↦ Fin.elim0 j)
  unfold read
  rw [Category.assoc, h, AddMonObj.comp_zero]
  rfl

end HigherTupleZeroExtensionTest
