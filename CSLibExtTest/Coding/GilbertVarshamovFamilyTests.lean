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

open Finset LinearCode

local notation "Word" => (Fin 2 → ZMod 2)
local notation "Code" => LinearCode (ZMod 2) (Fin 2)
local notation "generator(" v ")" => Matrix.of (fun _ : Fin 1 ↦ (v : Word))
local notation "line(" v ")" => ofGenerator (generator(v))
local notation "words" => Finset.erase (univ : Finset Word) 0
local notation "family" => @Finset.image Word Code (Classical.decEq _) (fun v ↦ line(v)) words
local notation "repetition" => (fun _ : Fin 2 ↦ (1 : ZMod 2))

private theorem rows_generator (v : Word) : Set.range (generator(v)).row = {v} := by
  ext u
  change (∃ _ : Fin 1, v = u) ↔ u ∈ ({v} : Set Word)
  simp [eq_comm]

private theorem mem_word_span {u v : Word} :
    u ∈ Submodule.span (ZMod 2) {v} ↔ u = 0 ∨ u = v := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    have hscalar : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hscalar a with rfl | rfl
    · exact Or.inl (zero_smul _ _)
    · exact Or.inr (one_smul _ _)
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

private theorem mem_family {C : Code} : C ∈ family ↔ ∃ v ≠ 0, line(v) = C := by
  simp

private theorem repetition_ne_zero : (repetition : Word) ≠ 0 := by decide

private theorem repetition_mem : line(repetition) ∈ family :=
  mem_family.mpr ⟨repetition, repetition_ne_zero, rfl⟩

private theorem rank_generator {v : Word} (hv : v ≠ 0) : (generator(v)).rank = 1 := by
  rw [Matrix.rank_eq_finrank_span_row, rows_generator]
  exact finrank_span_singleton hv

-- Without consulting the family lemma, count the nonzero words below each threshold.
-- There are none below 1, two unit words below 2, and all three nonzero words below 3.
example : ((univ : Finset Word).filter fun v ↦ v ≠ 0 ∧ hammingNorm v < 1).card = 0 := by decide
example : ((univ : Finset Word).filter fun v ↦ v ≠ 0 ∧ hammingNorm v < 2).card = 2 := by decide
example : ((univ : Finset Word).filter fun v ↦ v ≠ 0 ∧ hammingNorm v < 3).card = 3 := by decide

example : Finset.card family = 3 := by
  have hInj : Set.InjOn (fun v ↦ line(v)) ↑words := by
    intro u hu v _ huv
    change line(u) = line(v) at huv
    have hmem := (mem_ofGenerator_iff_mem_span_rows (G := generator(u)) (c := u)).mpr (by
      rw [rows_generator, mem_word_span]; exact Or.inr rfl)
    rw [huv, mem_ofGenerator_iff_mem_span_rows, rows_generator, mem_word_span] at hmem
    exact hmem.resolve_left (ne_of_mem_erase hu)
  exact (@card_image_of_injOn Word Code words (fun v ↦ line(v)) (Classical.decEq _) hInj).trans
    (by decide)

-- The repetition line has the single nonzero word 11, of weight two.
private theorem repetition_dist : (2 : ℕ∞) ≤ minDist (line(repetition)) := by
  rw [minDist_eq_minWeight, le_minWeight_iff]
  intro v hv hv₀
  rw [mem_ofGenerator_iff_mem_span_rows, rows_generator, mem_word_span] at hv
  rw [hv.resolve_left hv₀]
  have hWeight : hammingNorm (repetition : Word) = 2 := by decide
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
  have hmem := (mem_ofGenerator_iff_mem_span_rows (G := generator(v)) (c := v)).mpr (by
    rw [rows_generator, mem_word_span]; exact Or.inr rfl)
  have : (3 : ℕ) ≤ hammingNorm v := ENat.natCast_le_natCast.mp (hDist v hmem hv)
  omega

-- Check the rate form's floor on the repetition generator and its ceiling on the code.
example : (generator(repetition)).rank = ⌊(2 / 3 : ℝ) * 2⌋₊ :=
  (rank_generator repetition_ne_zero).trans
    ((Nat.floor_eq_iff' one_ne_zero).mpr (by norm_num)).symm

example : ∃ C ∈ family, (⌈(1 / 32 : ℝ) * 2⌉₊ : ℕ∞) ≤ minDist C := by
  have hCeil : ⌈(1 / 32 : ℝ) * 2⌉₊ = 1 := (Nat.ceil_eq_iff one_ne_zero).mpr (by norm_num)
  refine ⟨_, repetition_mem, ?_⟩
  simpa only [hCeil] using (show ((1 : ℕ) : ℕ∞) ≤ 2 by decide).trans repetition_dist

-- A client uses the uniform-family result with the three binary lines and d = 2.
example : ∃ C ∈ family, (2 : ℕ∞) ≤ minDist C := by
  refine GilbertVarshamov.exists_le_minDist_of_uniform_family.1 (k := 1) (d := 2) (W := 1) family
    ⟨_, repetition_mem⟩ le_rfl ?_ ?_ (by decide)
  · intro C hC
    obtain ⟨v, hv, rfl⟩ := mem_family.mp hC
    rw [finrank_ofGenerator]
    exact rank_generator hv
  · intro v hv
    -- The three nonzero words 01, 10, 11 each belong to exactly their own line.
    classical
    refine (congrArg Finset.card ?_).trans (card_singleton (line(v)))
    ext C
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hC, hmem⟩
      obtain ⟨u, _, rfl⟩ := mem_family.mp hC
      rw [mem_ofGenerator_iff_mem_span_rows, rows_generator, mem_word_span] at hmem
      rw [hmem.resolve_left hv]
    · rintro rfl
      refine ⟨mem_family.mpr ⟨v, hv, rfl⟩, ?_⟩
      rw [mem_ofGenerator_iff_mem_span_rows, rows_generator, mem_word_span]
      exact Or.inr rfl

-- A client of the rate form takes the family as input. The chosen generators let it
-- state dimension and uniformity via matrix rank and row span, without unfolding LinearCode.
open Classical in
example {δ r : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hr₀ : 0 < r)
    (hr : r < 1 - Real.binEntropy δ / Real.log 2) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (F : Finset (LinearCode (ZMod 2) (Fin n))) (W : ℕ)
      (G : LinearCode (ZMod 2) (Fin n) → Matrix (Fin ⌊r * n⌋₊) (Fin n) (ZMod 2)),
      F.Nonempty → (∀ C ∈ F, ofGenerator (G C) = C) → (∀ C ∈ F, (G C).rank = ⌊r * n⌋₊) →
      (∀ v : Fin n → ZMod 2, v ≠ 0 →
        (F.filter fun C ↦ v ∈ Submodule.span (ZMod 2) (Set.range (G C).row)).card = W) →
      ∃ C ∈ F, (⌈δ * n⌉₊ : ℕ∞) ≤ minDist C := by
  obtain ⟨N, hN⟩ := GilbertVarshamov.exists_le_minDist_of_uniform_family.2 hδ₀ hδ₁ hr₀ hr
  refine ⟨N, fun n hn F W G hF hG hDim hUniform ↦ hN n hn F (W := W) hF ?_ ?_⟩
  · intro C hC
    rw [← hG C hC, finrank_ofGenerator]
    exact hDim C hC
  · intro v hv
    refine (congrArg Finset.card ?_).trans (hUniform v hv)
    ext C
    simp only [mem_filter]
    refine and_congr_right fun hC ↦ ?_
    conv_lhs => rw [← hG C hC]
    exact mem_ofGenerator_iff_mem_span_rows

end Cslib.CodingTheory.GilbertVarshamovFamilyTests
