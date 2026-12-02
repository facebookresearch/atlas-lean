/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.List.Induction
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.GeneralizedMarkovTreeComputation

open MetaMathlibExt

private theorem farey_right : fareyTree [true] = ((1, 1), (2, 1), (1, 0)) := by
  simpa only [List.nil_append, fareyTree_nil, Bool.true_eq, ite_true] using
    fareyTree_append_singleton [] true

private theorem farey_left_right : fareyTree [false, true] = ((1, 2), (2, 3), (1, 1)) := by
  change fareyTree ([false] ++ [true]) = _
  rw [fareyTree_append_singleton, fareyTree_false]
  decide

-- Both first steps preserve the Farey-triple condition, checked by the absolute determinants.
example : IsFareyTriple (0, 1) (1, 2) (1, 1) ∧ IsFareyTriple (1, 1) (2, 1) (1, 0) := by
  simp only [isFareyTriple_iff]
  decide

-- The mixed-path vertex is a Farey triple and strictly ordered by cross multiplication.
example : let t := fareyTree [false, true]
    IsFareyTriple t.1 t.2.1 t.2.2 ∧
      t.1.1 * t.2.1.2 < t.2.1.1 * t.1.2 ∧ t.2.1.1 * t.2.2.2 < t.2.2.1 * t.2.1.2 := by
  rw [farey_left_right]
  simp only [isFareyTriple_iff]
  decide

-- The endpoints have positive coordinate sums, so each step increases the middle sum by
-- at least one. This bounds the search for 2/3 without using the theorem under test.
private theorem farey_size_lower (w : List Bool) :
    let t := fareyTree w
    0 < t.1.1 + t.1.2 ∧ 0 < t.2.2.1 + t.2.2.2 ∧
      w.length + 2 ≤ t.2.1.1 + t.2.1.2 := by
  induction w using List.reverseRecOn with
  | nil => rw [fareyTree_nil]; decide
  | append_singleton w dir ih =>
    rw [fareyTree_append_singleton, List.length_append, List.length_singleton]
    generalize fareyTree w = t at ih ⊢
    obtain ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ := t
    cases dir <;> simp at ih ⊢ <;> omega

-- Enumerate all paths of length at most three via the public root and last-step equations.
example : ∃! w, (fareyTree w).2.1 = (2, 3) := by
  refine ⟨[false, true], congrArg (fun t => t.2.1) farey_left_right, ?_⟩
  intro w hw
  have hlen : w.length ≤ 3 := by
    have h := (farey_size_lower w).2.2
    rw [hw] at h
    omega
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, w⟩⟩⟩⟩
  · rw [fareyTree_nil] at hw
    contradiction
  · change (fareyTree ([] ++ [a])).2.1 = _ at hw
    rw [fareyTree_append_singleton, fareyTree_nil] at hw
    cases a <;> norm_num at hw
  · change (fareyTree (([] ++ [a]) ++ [b])).2.1 = _ at hw
    rw [fareyTree_append_singleton, fareyTree_append_singleton, fareyTree_nil] at hw
    cases a <;> cases b <;> norm_num at hw
    rfl
  · change (fareyTree ((([] ++ [a]) ++ [b]) ++ [c])).2.1 = _ at hw
    rw [fareyTree_append_singleton, fareyTree_append_singleton, fareyTree_append_singleton,
      fareyTree_nil] at hw
    cases a <;> cases b <;> cases c <;> norm_num at hw
  · simp at hlen

example : ∃! w, (fareyTree w).2.1 = (2, 3) :=
  fareyTree_properties.2.2.1 2 3 (by decide) (by decide) (by decide)

private theorem markov_left_right : genMarkovTree 1 [false, true] = (13, 217, 3) := by
  change genMarkovTree 1 (([] ++ [false]) ++ [true]) = _
  rw [genMarkovTree_append_singleton, genMarkovTree_append_singleton, genMarkovTree_nil,
    genMarkovVieta_false, genMarkovVieta_true]
  decide

private theorem markov_right_left : genMarkovTree 1 [true, false] = (3, 217, 13) := by
  change genMarkovTree 1 (([] ++ [true]) ++ [false]) = _
  rw [genMarkovTree_append_singleton, genMarkovTree_append_singleton, genMarkovTree_nil,
    genMarkovVieta_true, genMarkovVieta_false]
  decide

-- At the Farey fraction 2/3 the Markov triple for k = 1 is (13, 217, 3).
example : (fareyTree [false, true]).2.1 = (2, 3) ∧
    genMarkovTree 1 [false, true] = (13, 217, 3) := ⟨congrArg (fun t => t.2.1) farey_left_right,
      markov_left_right⟩

example : IsGenMarkovCharNumber 13 217 3 67 :=
  (isGenMarkovCharNumber_iff_eq_abs (p := 4) (q := 67)
    ⟨-50, 3, by decide⟩ (by decide) (by decide)).mpr (by decide)

example (u : ℕ) (hu : IsGenMarkovCharNumber 13 217 3 u) : (217 : ℤ) ∣ 13 * u - 3 := by
  have hp : 0 < (fareyTree [false, true]).2.1.1 := by rw [farey_left_right]; decide
  have hl : (fareyTree [false, true]).2.1.1 < (fareyTree [false, true]).2.1.2 := by
    rw [farey_left_right]
    decide
  have h := genMarkovCharNumber_dvd_sub 1 [false, true] hp hl u
  rw [markov_left_right] at h
  exact h hu

-- At the Farey fraction 1/2 with k = 0, the characteristic number 2 gives 2² + 1 = 5.
example : 5 ∣ (2 : ℕ) ^ 2 + 0 * 2 + 1 := by
  have hp : 0 < (fareyTree [false]).2.1.1 := by rw [fareyTree_false]; decide
  have hl : (fareyTree [false]).2.1.1 < (fareyTree [false]).2.1.2 := by
    rw [fareyTree_false]
    decide
  have h := genMarkovCharNumber_sq_add 0 [false] hp hl 2
  rw [genMarkovTree_zero_false] at h
  exact h isGenMarkovCharNumber_one_five_two

-- Across 1/1 the reflected triple admits a characteristic number with only the opposite sign.
example : genMarkovTree 1 [true, false] = (3, 217, 13) ∧
    IsGenMarkovCharNumber 3 217 13 68 ∧ ¬ (217 : ℤ) ∣ 3 * 68 - 13 :=
  ⟨markov_right_left, (isGenMarkovCharNumber_iff_eq_abs (p := -1) (q := -68)
    ⟨-72, 1, by decide⟩ (by decide) (by decide)).mpr (by decide), by decide⟩
