/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleCoordinateIntersection
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-! The projections onto `{0,1}` and `{1,2}` overlap at the nonzero middle coordinate. -/

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

noncomputable section

namespace HigherTupleCoordinateIntersectionTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 8
private abbrev D (n : ℕ) := higherInfinitesimalsTuple R 2 n
private abbrev T := 𝟙_ Type

private def e : Fin 2 ↪ Fin 3 := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
private def f : Fin 2 ↪ Fin 3 := ⟨Fin.succ, Fin.succ_injective _⟩
private def singleton (j : Fin 3) : Fin 1 ↪ Fin 3 :=
  ⟨fun _ ↦ j, fun {_ _} _ ↦ Subsingleton.elim _ _⟩
private abbrev g := singleton 1
private def empty : Fin 0 ↪ Fin 3 := ⟨Fin.elim0, fun {i} ↦ Fin.elim0 i⟩

private lemma range_e : Set.range e = {j | j = 0 ∨ j = 1} := by
  ext j
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> decide
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private lemma range_f : Set.range f = {j | j = 1 ∨ j = 2} := by
  ext j
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> decide
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private lemma range_singleton (j : Fin 3) : Set.range (singleton j) = {i | i = j} := by
  ext i
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩

private lemma range_empty : Set.range empty = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨i, _⟩ ↦ Fin.elim0 i

private lemma intersection : Set.range g = Set.range e ∩ Set.range f := by
  rw [range_singleton, range_e, range_f]
  ext j
  fin_cases j <;> decide

private def value (i : Fin 3) : R := if i = 0 then 2 else if i = 1 then 4 else 6
private def coords (i : Fin 3) : T ⟶ R := ↾fun _ ↦ value i

private theorem equations (word : Fin 3 → Fin 3) : (∏ j, coords (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  rw [Fin.prod_univ_three]
  change value (word 0) * value (word 1) * value (word 2) = 0
  unfold value
  split_ifs <;> decide

private def input : T ⟶ D 3 := lift R 2 3 coords equations
private def read {n : ℕ} (z : T ⟶ D n) (j : Fin n) : R := (z ≫ coord R 2 n j) PUnit.unit
private def triple (z : T ⟶ D 3) : R × R × R := (read z 0, read z 1, read z 2)

private lemma read_input (i : Fin 3) : read input i = value i :=
  ConcreteCategory.congr_hom (lift_coord R 2 3 coords equations i) PUnit.unit

-- Evaluate the two original native operations rather than the projection comparison laws.
private lemma read_included {m : ℕ} (h : Fin m ↪ Fin 3) (z : T ⟶ D 3) (i : Fin m) :
    read (z ≫ coordinateProjection R 2 h) (h i) = read z (h i) := by
  unfold read coordinateProjection
  rw [Category.assoc, Category.assoc, zeroExtend_coord_image, select_coord]

private lemma read_omitted {m : ℕ} (h : Fin m ↪ Fin 3) (z : T ⟶ D 3) (j : Fin 3)
    (hj : j ∉ Set.range h) : read (z ≫ coordinateProjection R 2 h) j = 0 := by
  unfold read coordinateProjection
  rw [Category.assoc, Category.assoc, zeroExtend_coord_omitted R 2 h j hj,
    AddMonObj.comp_zero, AddMonObj.comp_zero]
  rfl

private lemma not_e₂ : (2 : Fin 3) ∉ Set.range e := by rw [range_e]; decide
private lemma not_f₀ : (0 : Fin 3) ∉ Set.range f := by rw [range_f]; decide
private lemma not_g₀ : (0 : Fin 3) ∉ Set.range g := by rw [range_singleton]; decide
private lemma not_g₂ : (2 : Fin 3) ∉ Set.range g := by rw [range_singleton]; decide

private lemma read_e₀ (z : T ⟶ D 3) :
    read (z ≫ coordinateProjection R 2 e) 0 = read z 0 := read_included e z 0
private lemma read_e₁ (z : T ⟶ D 3) :
    read (z ≫ coordinateProjection R 2 e) 1 = read z 1 := read_included e z 1
private lemma read_f₁ (z : T ⟶ D 3) :
    read (z ≫ coordinateProjection R 2 f) 1 = read z 1 := read_included f z 0
private lemma read_f₂ (z : T ⟶ D 3) :
    read (z ≫ coordinateProjection R 2 f) 2 = read z 2 := read_included f z 1
private lemma read_g₁ (z : T ⟶ D 3) :
    read (z ≫ coordinateProjection R 2 g) 1 = read z 1 := read_included g z 0

example : triple (input ≫ coordinateProjection R 2 e) = (2, 4, 0) := by
  rw [triple, read_e₀, read_e₁, read_omitted e _ 2 not_e₂, read_input, read_input]
  rfl

example : triple (input ≫ coordinateProjection R 2 f) = (0, 4, 6) := by
  rw [triple, read_omitted f _ 0 not_f₀, read_f₁, read_f₂, read_input, read_input]
  rfl

example : triple ((input ≫ coordinateProjection R 2 e) ≫ coordinateProjection R 2 f) =
    (0, 4, 0) := by
  rw [triple, read_omitted f _ 0 not_f₀, read_f₁, read_f₂, read_e₁,
    read_omitted e _ 2 not_e₂, read_input]
  rfl

example : triple ((input ≫ coordinateProjection R 2 f) ≫ coordinateProjection R 2 e) =
    (0, 4, 0) := by
  rw [triple, read_e₀, read_e₁, read_omitted e _ 2 not_e₂,
    read_omitted f _ 0 not_f₀, read_f₁, read_input]
  rfl

-- Transport along the explicit enumeration of the intersection subtype `{1}`.
example : triple (input ≫ coordinateProjection R 2 g) = (0, 4, 0) := by
  rw [triple, read_omitted g _ 0 not_g₀, read_g₁, read_omitted g _ 2 not_g₂, read_input]
  rfl

-- The canonical subtype enumeration retains the same middle coordinate, independently
-- of the composition law and of any chosen ordering of the subtype.
example [Fintype ↥(Set.range e ∩ Set.range f)] :
    triple (input ≫ coordinateProjection R 2 (intersectionEmbedding e f)) = (0, 4, 0) := by
  classical
  let k := intersectionEmbedding e f
  have hk : Set.range k = Set.range g := (range_intersectionEmbedding e f).trans intersection.symm
  have hk₀ : (0 : Fin 3) ∉ Set.range k := hk.symm ▸ not_g₀
  have hk₂ : (2 : Fin 3) ∉ Set.range k := hk.symm ▸ not_g₂
  have hk₁ : (1 : Fin 3) ∈ Set.range k :=
    hk.symm ▸ (show (1 : Fin 3) ∈ Set.range g from ⟨0, rfl⟩)
  obtain ⟨i, hi⟩ := hk₁
  have h := read_included k input i
  rw [hi, read_input] at h
  change triple (input ≫ coordinateProjection R 2 k) = _
  rw [triple, read_omitted k _ 0 hk₀, h, read_omitted k _ 2 hk₂]
  rfl

example : coordinateProjection R 2 e ≫ coordinateProjection R 2 f =
    coordinateProjection R 2 g := coordinateProjection_inter R 2 e f g intersection

example : triple (input ≫ coordinateProjection R 2 empty) = (0, 0, 0) := by
  have h (j : Fin 3) : j ∉ Set.range empty := by rw [range_empty]; exact fun hj ↦ hj
  rw [triple, read_omitted empty _ 0 (h 0), read_omitted empty _ 1 (h 1),
    read_omitted empty _ 2 (h 2)]

example : coordinateProjection R 2 (singleton 0) ≫ coordinateProjection R 2 (singleton 2) =
    coordinateProjection R 2 empty := by
  apply coordinateProjection_inter
  rw [range_empty, range_singleton, range_singleton]
  ext j
  fin_cases j <;> decide

-- The first singleton projection kills the coordinate the second would retain.
example : triple ((input ≫ coordinateProjection R 2 (singleton 0)) ≫
    coordinateProjection R 2 (singleton 2)) = (0, 0, 0) := by
  have omitted₀ : (0 : Fin 3) ∉ Set.range (singleton 2) := by rw [range_singleton]; decide
  have omitted₁ : (1 : Fin 3) ∉ Set.range (singleton 2) := by rw [range_singleton]; decide
  have omitted₂ : (2 : Fin 3) ∉ Set.range (singleton 0) := by rw [range_singleton]; decide
  have kept := read_included (singleton 2) (input ≫ coordinateProjection R 2 (singleton 0)) 0
  change read ((input ≫ coordinateProjection R 2 (singleton 0)) ≫
    coordinateProjection R 2 (singleton 2)) 2 =
      read (input ≫ coordinateProjection R 2 (singleton 0)) 2 at kept
  rw [triple, read_omitted _ _ 0 omitted₀, read_omitted _ _ 1 omitted₁, kept,
    read_omitted _ _ 2 omitted₂]

-- In the reversed order, the first singleton projection instead kills coordinate zero.
example : triple ((input ≫ coordinateProjection R 2 (singleton 2)) ≫
    coordinateProjection R 2 (singleton 0)) = (0, 0, 0) := by
  have omitted₀ : (0 : Fin 3) ∉ Set.range (singleton 2) := by rw [range_singleton]; decide
  have omitted₁ : (1 : Fin 3) ∉ Set.range (singleton 0) := by rw [range_singleton]; decide
  have omitted₂ : (2 : Fin 3) ∉ Set.range (singleton 0) := by rw [range_singleton]; decide
  have kept := read_included (singleton 0) (input ≫ coordinateProjection R 2 (singleton 2)) 0
  change read ((input ≫ coordinateProjection R 2 (singleton 2)) ≫
    coordinateProjection R 2 (singleton 0)) 0 =
      read (input ≫ coordinateProjection R 2 (singleton 2)) 0 at kept
  rw [triple, kept, read_omitted _ _ 0 omitted₀, read_omitted _ _ 1 omitted₁,
    read_omitted _ _ 2 omitted₂]

end HigherTupleCoordinateIntersectionTest
