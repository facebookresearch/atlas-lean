/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.GilbertVarshamovFamily
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Tests for the greedy Gilbert–Varshamov lemma for code families -/

namespace Cslib.CodingTheory.GilbertVarshamovFamilyTests

open Finset LinearCode Module

private abbrev Word := Fin 2 → ZMod 2

private noncomputable def line (v : Word) : Submodule (ZMod 2) Word :=
  Submodule.span (ZMod 2) {v}

private theorem mem_line {u v : Word} : u ∈ line v ↔ u = 0 ∨ u = v := by
  rw [line, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    have hscalar : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hscalar a with rfl | rfl
    · exact Or.inl (zero_smul _ _)
    · exact Or.inr (one_smul _ _)
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

private noncomputable def family : Finset (Submodule (ZMod 2) Word) := by
  classical
  exact ((univ : Finset Word).erase 0).image line

private theorem mem_family {C : Submodule (ZMod 2) Word} : C ∈ family ↔ ∃ v ≠ 0, line v = C := by
  classical
  simp [family]

private def repetition : Word := fun _ ↦ 1

private theorem repetition_ne_zero : repetition ≠ 0 := by decide

private theorem repetition_mem : line repetition ∈ family :=
  mem_family.mpr ⟨repetition, repetition_ne_zero, rfl⟩

private theorem dim_family (C : Submodule (ZMod 2) Word) (hC : C ∈ family) :
    finrank (ZMod 2) C = 1 := by
  obtain ⟨v, hv, rfl⟩ := mem_family.mp hC
  exact finrank_span_singleton hv

-- The three nonzero words 01, 10, 11 each belong to exactly their own line.
open scoped Classical in
private theorem filter_family (v : Word) (hv : v ≠ 0) :
    (family.filter fun C ↦ v ∈ C) = {line v} := by
  ext C
  constructor
  · intro h
    obtain ⟨u, _, rfl⟩ := mem_family.mp (mem_filter.mp h).1
    have hEq := (mem_line.mp (mem_filter.mp h).2).resolve_left hv
    simp [hEq]
  · intro h
    obtain rfl := mem_singleton.mp h
    exact mem_filter.mpr ⟨mem_family.mpr ⟨v, hv, rfl⟩, mem_line.mpr (Or.inr rfl)⟩

-- Without consulting the family lemma, count the nonzero words below each threshold.
-- There are none below 1, two unit words below 2, and all three nonzero words below 3.
example : ((univ : Finset Word).filter fun v ↦ v ≠ 0 ∧ hammingNorm v < 1).card = 0 := by decide
example : ((univ : Finset Word).filter fun v ↦ v ≠ 0 ∧ hammingNorm v < 2).card = 2 := by decide
example : ((univ : Finset Word).filter fun v ↦ v ≠ 0 ∧ hammingNorm v < 3).card = 3 := by decide

example : family.card = 3 := by
  classical
  have hInj : Set.InjOn line ↑((univ : Finset Word).erase 0) := by
    intro u hu v _ huv
    have hmem : u ∈ line u := mem_line.mpr (Or.inr rfl)
    rw [huv] at hmem
    exact (mem_line.mp hmem).resolve_left (ne_of_mem_erase hu)
  rw [family, card_image_of_injOn hInj]
  exact (show ((univ : Finset Word).erase 0).card = 3 by decide)

-- The repetition line has the single nonzero word 11, of weight two.
private theorem repetition_dist : (2 : ℕ∞) ≤ minDist (line repetition) := by
  rw [minDist_eq_minWeight, le_minWeight_iff]
  intro v hv hv₀
  rw [(mem_line.mp hv).resolve_left hv₀]
  have hWeight : hammingNorm repetition = 2 := by decide
  rw [hWeight]
  rfl

example : ∃ C ∈ family, (2 : ℕ∞) ≤ minDist C := ⟨_, repetition_mem, repetition_dist⟩

-- The strict inequality turns into equality at d = 3; no line has that distance.
example : (∑ j ∈ Ico 1 3, (2 : ℕ).choose j) * (2 ^ 1 - 1) = 2 ^ 2 - 1 := by decide

example : ¬ ∃ C ∈ family, (3 : ℕ∞) ≤ minDist C := by
  rintro ⟨C, hC, hDist⟩
  obtain ⟨v, hv, rfl⟩ := mem_family.mp hC
  have hWeight : hammingNorm v ≤ 2 := by
    simpa only [Fintype.card_fin] using hammingNorm_le_card_fintype (x := v)
  rw [minDist_eq_minWeight, le_minWeight_iff] at hDist
  have h := hDist v (mem_line.mpr (Or.inr rfl)) hv
  have : (3 : ℕ) ≤ hammingNorm v := by exact_mod_cast h
  omega

-- Check the rate form's floor and ceiling conventions on a concrete line at length two.
example : ∃ C ∈ family, finrank (ZMod 2) C = ⌊(2 / 3 : ℝ) * 2⌋₊ ∧
    (⌈(1 / 32 : ℝ) * 2⌉₊ : ℕ∞) ≤ minDist C := by
  have hFloor : ⌊(2 / 3 : ℝ) * 2⌋₊ = 1 := (Nat.floor_eq_iff' one_ne_zero).mpr (by norm_num)
  have hCeil : ⌈(1 / 32 : ℝ) * 2⌉₊ = 1 := (Nat.ceil_eq_iff one_ne_zero).mpr (by norm_num)
  exact ⟨_, repetition_mem, (dim_family _ repetition_mem).trans hFloor.symm,
    by simpa only [hCeil] using (show ((1 : ℕ) : ℕ∞) ≤ 2 by decide).trans repetition_dist⟩

-- A client uses the uniform-family result with the three binary lines and d = 2.
example : ∃ C ∈ family, (2 : ℕ∞) ≤ minDist C := by
  refine GilbertVarshamov.uniform_family_min_dist.1 (k := 1) (d := 2) (W := 1) family
    ⟨_, repetition_mem⟩ le_rfl dim_family (fun v hv ↦ ?_) (by decide)
  rw [filter_family v hv, card_singleton]

end Cslib.CodingTheory.GilbertVarshamovFamilyTests
