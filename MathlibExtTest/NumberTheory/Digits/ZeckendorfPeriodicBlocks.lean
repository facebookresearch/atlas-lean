/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ZeckendorfPeriodicBlocks

/-! # Tests for decomposition of proper blocks in nested Zeckendorf collections -/

open MetaMathlibExt

private def digits (j : ℕ) : ℕ := if j = 1 then 1 else 0

private def intervals : Set (ℕ × ℕ) := {(1, 2), (3, 3)}

private theorem proper_digits : IsProperLStarBlock [1, 0] digits 1 3 := by
  apply isProperLStarBlock_iff.mpr
  refine ⟨by decide, ?_, by decide, ?_⟩
  · intro j hj
    have h : j = 1 ∨ j = 2 := by
      obtain ⟨h₁, h₂⟩ := hj
      omega
    rcases h with rfl | rfl <;> decide
  · intro j hj
    have h : j = 1 := by
      by_contra hn
      exact hj (ite_eq_right hn)
    subst j
    exact ⟨by decide, by decide⟩

-- Compute the disjoint decomposition without using Lemma 9. The interval ending at 3
-- is present even though its digit is zero, and the interval [1, 2] has a nonempty prefix.
example : IsLStarBlockSum [1, 1] intervals digits ∧ (∀ p ∈ intervals, p.2 ≤ 3) ∧
    (3, 3) ∈ intervals ∧ digits 3 = 0 := by
  refine ⟨isLStarBlockSum_iff.mpr ⟨?_, ?_, ?_⟩, ?_, by simp [intervals], by decide⟩
  · intro p hp q hq hne
    simp only [intervals, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact (hne rfl).elim
    · exact Set.disjoint_left.mpr fun j hj hk => (show j ≤ 2 from hj.2).not_gt
        (show 2 < j from lt_of_lt_of_le (by decide) hk.1)
    · exact Set.disjoint_left.mpr fun j hj hk => (show j ≤ 2 from hk.2).not_gt
        (show 2 < j from lt_of_lt_of_le (by decide) hj.1)
    · exact (hne rfl).elim
  · intro p hp
    simp only [intervals, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · refine ⟨by decide, ?_, by decide⟩
      intro j hj
      have heq : j = 1 := by
        obtain ⟨h₁, h₂⟩ := hj
        omega
      subst j
      decide
    · refine ⟨by decide, ?_, by decide⟩
      intro j hj
      exact (hj.2.not_ge hj.1).elim
  · intro j hj
    have heq : j = 1 := by
      by_contra hn
      exact hj (ite_eq_right hn)
    subst j
    exact Set.mem_iUnion₂.mpr ⟨(1, 2), by simp [intervals], ⟨by decide, by decide⟩⟩
  · intro p hp
    simp only [intervals, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> decide

-- The public lemma accepts the same proper block when the pair is assumed nested.
example (hsub : periodicZeckendorfCollection [1, 0] ⊂ periodicZeckendorfCollection [1, 1]) :
    ∃ I, IsLStarBlockSum [1, 1] I digits ∧ (∀ p ∈ I, p.2 ≤ 3) ∧ ∃ a, (a, 3) ∈ I :=
  exists_lStarBlockSum_of_properLStarBlock [1, 0] [1, 1] (by decide) (by decide) (by decide)
    (by decide) hsub proper_digits (fun h => by simpa [digits] using congrFun h 1)

-- The digits `1, 0` form a complete block for `[1, 1]`.
-- Cutting at its start preserves the represented tail, even with an uncovered zero before it.
example : (fun i => if i < 1 then 0 else digits i) ∈ lStarCollection [1, 1] := by
  have eq : (fun i => if i < 1 then 0 else digits i) = digits := by
    funext i
    split_ifs with h
    · have e : i = 0 := by omega
      subst i; decide
    · rfl
  rw [eq]
  refine ⟨fun h => by simpa [digits] using congrFun h 1, {(1, 2)}, ?_⟩
  refine isLStarBlockSum_iff.mpr ⟨by simp, ?_, ?_⟩
  · intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    refine ⟨by decide, ?_, by decide⟩
    intro i hi
    have e : i = 1 := by
      obtain ⟨h₁,h₂⟩ := hi
      change 1 ≤ i at h₁
      change i < 2 at h₂
      omega
    subst i; decide
  · intro i hi
    have e : i = 1 := by by_contra h; exact hi (ite_eq_right h)
    subst i
    exact Set.mem_iUnion₂.mpr ⟨(1, 2), rfl, by decide⟩

-- Reversing the maximal-block comparison is not needed: equality is an allowed boundary case.
example {L L' : List ℕ} (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    (hL' : 2 ≤ L'.length) (he' : L'.getD 0 0 ≠ 0)
    (hs : periodicZeckendorfCollection L ⊂ periodicZeckendorfCollection L')
    {x : ℕ → ℕ} (hx : x ∈ lStarCollection L') (b : ℕ) (I : Set (ℕ × ℕ))
    (hi : IsLStarBlockSum L I (fun i => if i < b then x i else 0)) (hb : ∀ p ∈ I, p.2 < b)
    (eq : maxLStarBlock L b = fun i => if i < b then 0 else x i) :
    maxLStarBlock L b ∈ lStarCollection L' := by
  rw [eq]
  exact mem_lStarCollection_of_lStarBar_decomposition L L' hL he hL' he' hs hx hi hb (Or.inl eq)
