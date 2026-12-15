/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Reduction.OrCompose
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Reduction.FifthMetricCnf

/-! # OR-composition of dense CNF-SAT into the closest permutation instance

For a list of dense CNF instances the OR-composition gives a uniform CNF with `n'` slots, and the
rows of its closest permutation instance have radius `2n'+2` (the four move metrics) or
`2(2n'+2)` (the ordered framed breakpoint distance).
-/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Cslib.Complexity.DenseSAT OrCompose HammingCnf

lemma le_foldl_max (l : List ℕ) (b : ℕ) : b ≤ l.foldl max b := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih => exact le_trans (le_max_left b a) (ih (max b a))

lemma le_foldl_max_of_mem {l : List ℕ} {a : ℕ} (ha : a ∈ l) (b : ℕ) : a ≤ l.foldl max b := by
  induction l generalizing b with
  | nil => simp at ha
  | cons y l ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · exact le_trans (le_max_right b a) (le_foldl_max l (max b a))
    · exact ih h (max b y)

lemma length_le_widthOf {xs : List (List Bool)} {x : List Bool} (hx : x ∈ xs) :
    x.length ≤ widthOf xs :=
  le_foldl_max_of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩) 0

lemma compose_clause_length (xs : List (List Bool)) :
    ∀ c ∈ (compose xs).2, c.length ≤ (compose xs).1 := by
  intro c' hc'
  have hsat : compose xs = (Nat.size xs.length + widthOf xs,
      taggedClauses (Nat.size xs.length) (widthOf xs)
        (padFormulas (Nat.size xs.length) (xs.map decodeCNF))) := rfl
  rw [hsat] at hc' ⊢
  obtain ⟨k, φ, c, hφ, hc, rfl⟩ := (mem_taggedClauses _ _ _ _).mp hc'
  have hcW : c.length ≤ widthOf xs := by
    unfold padFormulas at hφ
    rcases List.mem_append.mp (List.mem_of_getElem? hφ : φ ∈ _) with h | h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact le_trans (length_decodeCNF_le x c hc) (length_le_widthOf hx)
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
      obtain rfl : c = [] := by simpa using hc
      simp
  simp only [List.length_append, length_selSlots, padClause, List.length_replicate]
  omega

/-- The closest permutation instance of the OR-composition, for the four move metrics. -/
noncomputable def closestInstMoves (xs : List (List Bool)) : Instance :=
  ((permRows (compose xs).1 ((compose xs).2.map (toSlots (compose xs).1))),
    2 * (compose xs).1 + 2)

/-- The closest permutation instance of the OR-composition, for the breakpoint distance. -/
noncomputable def closestInstBreakpoint (xs : List (List Bool)) : Instance :=
  ((ladderRows (compose xs).1 ((compose xs).2.map (toSlots (compose xs).1))),
    2 * (2 * (compose xs).1 + 2))

theorem accepts_closestInstMoves_iff (m : Move) (xs : List (List Bool)) :
    accepts (.moves m) .closest none (closestInstMoves xs) = true ↔ ∃ x ∈ xs, SAT x := by
  rw [← compose_sat]
  have hlen := compose_clause_length xs
  unfold closestInstMoves
  generalize compose xs = p at hlen ⊢
  obtain ⟨n', φ⟩ := p
  rw [accepts_permRows_iff m]
  rw [sat_iff_slots n' φ hlen]
  simp only [List.mem_map]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, fun c hc => ha _ ⟨c, hc, rfl⟩⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    exact ha c hc

theorem accepts_closestInstBreakpoint_iff (xs : List (List Bool)) :
    accepts .breakpoint .closest none (closestInstBreakpoint xs) = true ↔ ∃ x ∈ xs, SAT x := by
  rw [← compose_sat]
  have hlen := compose_clause_length xs
  unfold closestInstBreakpoint
  generalize compose xs = p at hlen ⊢
  obtain ⟨n', φ⟩ := p
  rw [accepts_ladderRows_iff_sat]
  rw [sat_iff_slots n' φ hlen]
  simp only [List.mem_map]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, fun c hc => ha _ ⟨c, hc, rfl⟩⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    exact ha c hc

lemma compose_fst (xs : List (List Bool)) :
    (compose xs).1 = Nat.size xs.length + widthOf xs := rfl

lemma closestInstMoves_radius (xs : List (List Bool)) :
    (closestInstMoves xs).2 ≤ 4 * (Nat.size xs.length + widthOf xs) + 4 := by
  change 2 * (compose xs).1 + 2 ≤ _
  rw [compose_fst]; omega

lemma closestInstBreakpoint_radius (xs : List (List Bool)) :
    (closestInstBreakpoint xs).2 ≤ 4 * (Nat.size xs.length + widthOf xs) + 4 := by
  change 2 * (2 * (compose xs).1 + 2) ≤ _
  rw [compose_fst]; omega

end Cslib.Complexity.PermutationConsensus.ClosestSearch
