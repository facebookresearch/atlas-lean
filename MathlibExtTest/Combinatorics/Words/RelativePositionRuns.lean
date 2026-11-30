/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.RelativePositionRuns

/-! # Tests for relative position and runs of letters -/

namespace MetaMathlibExt.relativePosition_monotonicity_runs

-- Identify an occurrence position independently by enumerating exactly the matching indices.
private theorem position_of_enum {w : ℕ → Bool} {b : Bool} (f : ℕ → ℕ) (hf : StrictMono f)
    (he : ∀ x, w x = b ↔ ∃ m, f m = x) (n : ℕ) : letterPosition w b (n + 1) = f n := by
  let p (x : ℕ) := w x = b
  have hit (m : ℕ) : p (f m) := (he _).2 ⟨m, rfl⟩
  have hi : (Set.ofPred p).Infinite :=
    (Set.infinite_range_of_injective hf.injective).mono (Set.range_subset_iff.mpr hit)
  have h := Nat.nth_comp_of_strictMono (p := p) (n := n) hf (fun x hx => (he x).1 hx)
    (fun hfin => (hi hfin).elim)
  have hall : Nat.nth (fun i => p (f i)) n = n := Nat.nth_of_forall fun i _ => hit i
  simpa only [letterPosition, Nat.add_sub_cancel, hall] using h.symm

private def aab (i : ℕ) : Bool := decide (i % 3 < 2)

private theorem aab_relative (n : ℕ) :
    relativePosition aab (n + 1) = (3 * n + 2 : ℕ) - (↑(n + n / 2) : ℤ) := by
  have a := position_of_enum (w := aab) (b := true) (fun k => k + k / 2)
    (fun _ _ h => by dsimp; omega) (fun x => by
      simp only [aab, decide_eq_true_eq]
      exact ⟨fun h => ⟨x - x / 3, by omega⟩, fun ⟨m, hm⟩ => by omega⟩) n
  have b := position_of_enum (w := aab) (b := false) (fun k => 3 * k + 2)
    (fun _ _ h => by dsimp; omega) (fun x => by
      simp only [aab, decide_eq_false_iff_not]
      exact ⟨fun h => ⟨x / 3, by omega⟩, fun ⟨m, hm⟩ => by omega⟩) n
  rw [relativePosition, a, b]

-- (aab)^ω meets the strict premise at every positive rank, not just on a prefix.
example : ¬ ∃ i, aab i = false ∧ aab (i + 1) = false := by
  have hw : BothLettersInfinite aab := by
    constructor <;> apply Set.infinite_of_forall_exists_gt <;> intro n
    · exact ⟨3 * (n + 1), by simp [aab], by omega⟩
    · exact ⟨3 * n + 2, by simp [aab, Nat.add_mod], by omega⟩
  apply (relativePosition_monotonicity_runs hw rfl).1
  rintro (_ | n) hn
  · omega
  · rw [aab_relative n, aab_relative (n + 1)]
    omega

-- In (aabb)^ω the two occurrence positions differ by two at every positive rank,
-- yet bb occurs. Weak increase would not suffice in clause (a).
private def aabb (i : ℕ) : Bool := decide (i % 4 < 2)

private theorem aabb_relative (n : ℕ) : relativePosition aabb (n + 1) = 2 := by
  have a := position_of_enum (w := aabb) (b := true) (fun k => 4 * (k / 2) + k % 2)
    (fun _ _ h => by dsimp; omega) (fun x => by
      simp only [aabb, decide_eq_true_eq]
      exact ⟨fun h => ⟨2 * (x / 4) + x % 4, by omega⟩, fun ⟨m, hm⟩ => by omega⟩) n
  have b := position_of_enum (w := aabb) (b := false) (fun k => 4 * (k / 2) + k % 2 + 2)
    (fun _ _ h => by dsimp; omega) (fun x => by
      simp only [aabb, decide_eq_false_iff_not]
      exact ⟨fun h => ⟨2 * (x / 4) + (x % 4 - 2), by omega⟩, fun ⟨m, hm⟩ => by omega⟩) n
  rw [relativePosition, a, b]
  omega

example : BothLettersInfinite aabb ∧ aabb 0 = true ∧
    (∀ n, 1 ≤ n → relativePosition aabb n ≤ relativePosition aabb (n + 1)) ∧
    ∃ i, aabb i = false ∧ aabb (i + 1) = false := by
  refine ⟨?_, rfl, ?_, 2, rfl, rfl⟩
  · constructor <;> apply Set.infinite_of_forall_exists_gt <;> intro n
    · exact ⟨4 * (n + 1), by simp [aabb], by omega⟩
    · exact ⟨4 * n + 2, by simp [aabb, Nat.add_mod], by omega⟩
  · rintro (_ | n) hn
    · omega
    · rw [aabb_relative n, aabb_relative (n + 1)]

-- In (ab)^ω there is no bb. Clause (b) gives a weak inequality, not a strict one.
private def ab (i : ℕ) : Bool := decide (i % 2 = 0)

example : (∀ n, 1 ≤ n → relativePosition ab n ≤ relativePosition ab (n + 1)) ∧
    ¬ relativePosition ab 1 < relativePosition ab 2 := by
  have hw : BothLettersInfinite ab := by
    constructor <;> apply Set.infinite_of_forall_exists_gt <;> intro n
    · exact ⟨2 * (n + 1), by simp [ab], by omega⟩
    · exact ⟨2 * n + 1, by simp [ab, Nat.add_mod], by omega⟩
  have blocks (i : ℕ) : ab (2 * i) ≠ ab (2 * i + 1) := by simp [ab, Nat.add_mod]
  constructor
  · apply (relativePosition_monotonicity_runs hw rfl).2.1
    rintro ⟨i, hi, hi'⟩
    simp only [ab, decide_eq_false_iff_not] at hi hi'
    omega
  · rw [relativePosition_of_dimers blocks 1 le_rfl, relativePosition_of_dimers blocks 2 (by decide)]
    decide

-- The period abbbabaa has bbb at position 1 and aaa at position 6 (across the join).
private def mixed (i : ℕ) : Bool := decide (i % 8 = 0 ∨ i % 8 = 4 ∨ 6 ≤ i % 8)

private theorem mixed_infinite : BothLettersInfinite mixed := by
  constructor <;> apply Set.infinite_of_forall_exists_gt <;> intro n
  · exact ⟨8 * (n + 1), by simp [mixed], by omega⟩
  · exact ⟨8 * n + 1, by simp [mixed, Nat.add_mod], by omega⟩

-- Each length-three run supplies one offset for BOTH adjacent increments, endpoints included.
example : (∃ n, relativePosition mixed (n + 2) ≤ relativePosition mixed (n + 1) ∧
      relativePosition mixed (n + 3) ≤ relativePosition mixed (n + 2)) ∧
    (∃ n, relativePosition mixed (n + 1) ≤ relativePosition mixed (n + 2) ∧
      relativePosition mixed (n + 2) ≤ relativePosition mixed (n + 3)) := by
  have runs := relativePosition_monotonicity_runs mixed_infinite rfl
  have bs : ∃ i, ∀ j < 3, mixed (i + j) = false := by
    refine ⟨1, fun j hj => ?_⟩
    simp only [mixed, decide_eq_false_iff_not]; omega
  have as_ : ∃ i, ∀ j < 3, mixed (i + j) = true := by
    refine ⟨6, fun j hj => ?_⟩
    simp only [mixed, decide_eq_true_eq]; omega
  obtain ⟨b, hb⟩ := runs.2.2.1 3 bs
  obtain ⟨a, ha⟩ := runs.2.2.2 3 as_
  have hb₁ := hb 1 le_rfl (by decide)
  have hb₂ := hb 2 (by decide) le_rfl
  have ha₁ := ha 1 le_rfl (by decide)
  have ha₂ := ha 2 (by decide) le_rfl
  simp only [Nat.add_assoc, Nat.reduceAdd] at hb₁ hb₂ ha₁ ha₂
  exact ⟨⟨b, by omega, by omega⟩, ⟨a, by omega, by omega⟩⟩

-- The first two increments are strictly negative; the next two are strictly positive.
-- These ranks distinguish the direction of subtraction and exercise the initial offset zero.
private theorem mixed_position {b : Bool} {i m : ℕ} (h : mixed i = b)
    (hc : Nat.count (fun k => mixed k = b) i = m) : letterPosition mixed b (m + 1) = i := by
  simpa only [letterPosition, Nat.add_sub_cancel, hc] using
    (Nat.nth_count (p := fun k => mixed k = b) h)

example : (List.range 5).map (fun m => relativePosition mixed (m + 1)) = [1, -2, -3, -2, 1] := by
  have pos (b : Bool) (i m : ℕ) (h : mixed i = b) (hc : Nat.count (fun k => mixed k = b) i = m) :=
    mixed_position h hc
  change [relativePosition mixed 1, relativePosition mixed 2, relativePosition mixed 3,
    relativePosition mixed 4, relativePosition mixed 5] = _
  simp only [relativePosition, pos true 0 0 (by decide) (by decide),
    pos false 1 0 (by decide) (by decide), pos true 4 1 (by decide) (by decide),
    pos false 2 1 (by decide) (by decide), pos true 6 2 (by decide) (by decide),
    pos false 3 2 (by decide) (by decide), pos true 7 3 (by decide) (by decide),
    pos false 5 3 (by decide) (by decide), pos true 8 4 (by decide) (by decide),
    pos false 9 4 (by decide) (by decide)]
  decide

-- For both k = 0 and k = 1 an actual factor exists for each letter, but neither
-- window has a positive increment index. In particular rank zero is never inspected.
example (k : ℕ) (hk : k ≤ 1) :
    (∃ n, ∀ j, 1 ≤ j → j ≤ k - 1 →
      relativePosition mixed (n + j + 1) - relativePosition mixed (n + j) ≤ 0) ∧
    (∃ n, ∀ j, 1 ≤ j → j ≤ k - 1 →
      0 ≤ relativePosition mixed (n + j + 1) - relativePosition mixed (n + j)) ∧
    ¬ ∃ j, 1 ≤ j ∧ j ≤ k - 1 := by
  have runs := (relativePosition_monotonicity_runs mixed_infinite rfl).2.2
  refine ⟨runs.1 k ⟨1, ?_⟩, runs.2 k ⟨0, ?_⟩, by omega⟩ <;> intro j hj <;>
    obtain rfl : j = 0 := by omega
  · rfl
  · rfl

-- In abbbab(aab)^ω the only two consecutive nonpositive increments start at rank one.
private def initialRun (i : ℕ) : Bool := decide (i = 0 ∨ i = 4 ∨ 6 ≤ i ∧ i % 3 < 2)

private def aPos (m : ℕ) := if m = 0 then 0 else if m = 1 then 4 else 3 + m + m / 2
private def bPos (m : ℕ) := if m < 3 then m + 1 else 3 * m - 4

private theorem initialRun_relative (m : ℕ) :
    relativePosition initialRun (m + 1) = (bPos m : ℤ) - aPos m := by
  have a := position_of_enum (w := initialRun) (b := true) aPos (by
    intro i j hij; unfold aPos; split_ifs <;> omega) (fun i => by
      simp only [initialRun, decide_eq_true_eq]
      constructor
      · intro hi; exact ⟨i - i / 3 - 2, by unfold aPos; split_ifs <;> omega⟩
      · rintro ⟨k, rfl⟩; unfold aPos; split_ifs <;> omega) m
  have b := position_of_enum (w := initialRun) (b := false) bPos (by
    intro i j hij; unfold bPos; split_ifs <;> omega) (fun i => by
      simp only [initialRun, decide_eq_false_iff_not]
      constructor
      · intro hi
        refine ⟨if i < 4 then i - 1 else (i + 4) / 3, ?_⟩
        unfold bPos; split_ifs <;> omega
      · rintro ⟨k, rfl⟩
        by_cases hk : k < 3
        · rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with rfl | rfl | rfl <;> decide
        · rw [bPos, ite_eq_right hk]
          omega) m
  rw [relativePosition, a, b]

example : ∀ n, (∀ j, 1 ≤ j → j ≤ 2 →
    relativePosition initialRun (n + j + 1) - relativePosition initialRun (n + j) ≤ 0) ↔ n = 0 := by
  have hw : BothLettersInfinite initialRun := by
    constructor <;> apply Set.infinite_of_forall_exists_gt <;> intro i
    · refine ⟨3 * i + 6, ?_, by omega⟩
      change decide _ = true; simp only [decide_eq_true_eq]; omega
    · refine ⟨3 * i + 8, ?_, by omega⟩
      change decide _ = false; simp only [decide_eq_false_iff_not]; omega
  have run : ∃ i, ∀ j < 3, initialRun (i + j) = false := by
    refine ⟨1, fun j hj => ?_⟩
    simp only [initialRun, decide_eq_false_iff_not]; omega
  have forced (n : ℕ) (h : relativePosition initialRun (n + 2 + 1) ≤
      relativePosition initialRun (n + 2)) : n = 0 := by
    rw [initialRun_relative (n + 2), initialRun_relative (n + 1)] at h
    unfold aPos bPos at h
    split_ifs at h <;> omega
  obtain ⟨n, h⟩ := (relativePosition_monotonicity_runs hw rfl).2.2.1 3 run
  have h₂ := h 2 (by decide) le_rfl
  obtain rfl : n = 0 := forced n (by omega)
  intro n
  constructor
  · intro hn
    have := hn 2 (by decide) le_rfl
    exact forced n (by omega)
  · rintro rfl
    exact h

end MetaMathlibExt.relativePosition_monotonicity_runs
