/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdSingleComponentRelIso
import Mathlib.Algebra.Ring.Int.Parity

/-!
# Tests for single-component degree-2 exact covering system digraphs

Loop uniqueness excludes two positive slopes. Loops and cycles of lengths two
and three restrict the alternatives for connected digraphs with negative slopes.
Translated examples also exercise both orders of mixed slopes.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Proposition 2
(`integers-2026-A107-prop-2`).
-/

namespace MathlibExtTest.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdSingleComponentRelIso

open MetaMathlibExt

private theorem connected_loop_unique (d₁ d₂ x y : ℤ)
    (hd₁ : d₁ = 2 ∨ d₁ = -2) (hd₂ : d₂ = 2 ∨ d₂ = -2) (ha : Odd (x - y))
    (h : ∀ m n, Relation.EqvGen (ecsdAdj ![d₁, d₂] ![x, y]) m n)
    (m n : ℤ) (hm : ecsdAdj ![d₁, d₂] ![x, y] m m)
    (hn : ecsdAdj ![d₁, d₂] ![x, y] n n) : m = n := by
  rcases ecsd_single_component_relIso d₁ d₂ x y hd₁ hd₂ ha h with
    he | ⟨a, _, ⟨e⟩⟩
  · obtain ⟨e⟩ := he
    apply e.injective
    have hm' := e.map_rel_iff.mpr hm
    have hn' := e.map_rel_iff.mpr hn
    rw [ecsdAdj_two] at hm' hn'
    omega
  · apply e.injective
    have hm' := e.map_rel_iff.mpr hm
    have hn' := e.map_rel_iff.mpr hn
    rw [ecsdAdj_two] at hm' hn'
    omega

example (x y : ℤ) (ha : Odd (x - y)) :
    ¬ ∀ m n, Relation.EqvGen (ecsdAdj ![2, 2] ![x, y]) m n := by
  intro h
  have he := connected_loop_unique 2 2 x y (Or.inl rfl) (Or.inl rfl) ha h (-x) (-y)
    (by rw [ecsdAdj_two]; omega) (by rw [ecsdAdj_two]; omega)
  rw [Int.odd_iff] at ha
  omega

example (h : ∀ m n, Relation.EqvGen (ecsdAdj ![2, -2] ![3, -8]) m n)
    (m : ℤ) (hm : ecsdAdj ![2, -2] ![3, -8] m m) : m = -3 := by
  exact connected_loop_unique 2 (-2) 3 (-8) (Or.inl rfl) (Or.inr rfl)
    (by rw [Int.odd_iff]; decide) h m (-3) hm (by rw [ecsdAdj_two]; omega)

example (h : ∀ m n, Relation.EqvGen (ecsdAdj ![-2, 2] ![-8, 3]) m n)
    (m : ℤ) (hm : ecsdAdj ![-2, 2] ![-8, 3] m m) : m = -3 := by
  exact connected_loop_unique (-2) 2 (-8) 3 (Or.inr rfl) (Or.inl rfl)
    (by rw [Int.odd_iff]; decide) h m (-3) hm (by rw [ecsdAdj_two]; omega)

example (h : ∀ m n, Relation.EqvGen (ecsdAdj ![-2, -2] ![6, 7]) m n) :
    Nonempty (ecsdAdj ![-2, -2] ![6, 7] ≃r ecsdAdj ![2, -2] ![0, 1]) ∨
      Nonempty (ecsdAdj ![-2, -2] ![6, 7] ≃r ecsdAdj ![-2, -2] ![1, 0]) := by
  rcases ecsd_single_component_relIso (-2) (-2) 6 7 (Or.inr rfl) (Or.inr rfl)
      (by rw [Int.odd_iff]; decide) h with he | ⟨a, ha, ⟨e⟩⟩
  · exact Or.inl he
  · have hm : ecsdAdj ![-2, -2] ![6, 7] 2 2 := by rw [ecsdAdj_two]; omega
    have hm' := e.map_rel_iff.mpr hm
    rw [ecsdAdj_two] at hm'
    have ha0 : a = 0 := by omega
    subst a
    exact Or.inr ⟨e⟩

example (h : ∀ m n, Relation.EqvGen (ecsdAdj ![-2, -2] ![7, 8]) m n) :
    Nonempty (ecsdAdj ![-2, -2] ![7, 8] ≃r ecsdAdj ![-2, -2] ![1, 2]) := by
  have h23 : ecsdAdj ![-2, -2] ![7, 8] 2 3 := by rw [ecsdAdj_two]; omega
  have h32 : ecsdAdj ![-2, -2] ![7, 8] 3 2 := by rw [ecsdAdj_two]; omega
  rcases ecsd_single_component_relIso (-2) (-2) 7 8 (Or.inr rfl) (Or.inr rfl)
      (by rw [Int.odd_iff]; decide) h with he | ⟨a, ha, ⟨e⟩⟩
  · obtain ⟨e⟩ := he
    have h23' := e.map_rel_iff.mpr h23
    have h32' := e.map_rel_iff.mpr h32
    have hne : e 2 ≠ e 3 := fun he => (by have := e.injective he; omega)
    rw [ecsdAdj_two] at h23' h32'
    omega
  · have h23' := e.map_rel_iff.mpr h23
    have h32' := e.map_rel_iff.mpr h32
    have hne : e 2 ≠ e 3 := fun he => (by have := e.injective he; omega)
    rw [ecsdAdj_two] at h23' h32'
    have ha2 : a = 2 := by omega
    subst a
    exact ⟨e⟩

example (h : ∀ m n, Relation.EqvGen (ecsdAdj ![-2, -2] ![7, 10]) m n) :
    ∃ a : ℤ, a % 3 = 1 ∧
      Nonempty (ecsdAdj ![-2, -2] ![7, 10] ≃r ecsdAdj ![-2, -2] ![1, a]) := by
  have h23 : ecsdAdj ![-2, -2] ![7, 10] 2 3 := by rw [ecsdAdj_two]; omega
  have h34 : ecsdAdj ![-2, -2] ![7, 10] 3 4 := by rw [ecsdAdj_two]; omega
  have h42 : ecsdAdj ![-2, -2] ![7, 10] 4 2 := by rw [ecsdAdj_two]; omega
  rcases ecsd_single_component_relIso (-2) (-2) 7 10 (Or.inr rfl) (Or.inr rfl)
      (by rw [Int.odd_iff]; decide) h with he | ⟨a, ha, ⟨e⟩⟩
  · obtain ⟨e⟩ := he
    have h23' := e.map_rel_iff.mpr h23
    have h34' := e.map_rel_iff.mpr h34
    have h42' := e.map_rel_iff.mpr h42
    have hne : e 2 ≠ e 3 := fun he => (by have := e.injective he; omega)
    rw [ecsdAdj_two] at h23' h34' h42'
    omega
  · have h23' := e.map_rel_iff.mpr h23
    have h34' := e.map_rel_iff.mpr h34
    have h42' := e.map_rel_iff.mpr h42
    have hne : e 2 ≠ e 3 := fun he => (by have := e.injective he; omega)
    rw [ecsdAdj_two] at h23' h34' h42'
    refine ⟨a, ?_, ⟨e⟩⟩
    omega

end MathlibExtTest.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdSingleComponentRelIso
