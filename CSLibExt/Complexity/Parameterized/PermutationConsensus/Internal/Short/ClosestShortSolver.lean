/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortMetric
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Closest Short Solver -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace

open Equiv Equiv.Perm Finset
open scoped BigOperators

variable {n : ℕ}

def nearOne (t : ℕ) (j : Fin n) : Finset (Fin n) :=
  univ.filter fun i => i.val ≤ j.val + t ∧ j.val ≤ i.val + t

private lemma mem_nearOne {t : ℕ} {i j : Fin n} : i ∈ nearOne t j ↔ Close t i j := by
  simp [nearOne, Close]

private lemma card_nearOne_le (t : ℕ) (j : Fin n) : (nearOne t j).card ≤ 2 * t + 1 := by
  have hs : (nearOne t j).map Fin.valEmbedding ⊆ Icc (j.val - t) (j.val + t) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
    have h := mem_nearOne.mp hi
    unfold Close at h
    exact mem_Icc.mpr ⟨by change j.val - t ≤ i.val; omega, h.1⟩
  have h := card_le_card hs
  rw [card_map, Nat.card_Icc] at h
  omega

/- All positions at distance at most `t` from some seed. -/
def neighborhood (t : ℕ) (s : Finset (Fin n)) : Finset (Fin n) := s.biUnion (nearOne t)

lemma mem_neighborhood {t : ℕ} {s : Finset (Fin n)} {i : Fin n} :
    i ∈ neighborhood t s ↔ ∃ j ∈ s, Close t i j := by
  simp only [neighborhood, mem_biUnion, mem_nearOne]

lemma card_neighborhood_le (t : ℕ) (s : Finset (Fin n)) :
    (neighborhood t s).card ≤ (2 * t + 1) * s.card := by
  calc
    (neighborhood t s).card ≤ ∑ j ∈ s, (nearOne t j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ s, (2 * t + 1) := sum_le_sum fun j _ => card_nearOne_le t j
    _ = (2 * t + 1) * s.card := by simp [Nat.mul_comm]

def startsNear (t : ℕ) (s : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (i ∈ neighborhood t s)

private lemma mem_startsNear {t : ℕ} {s : Finset (Fin n)} {i : Fin n} :
    i ∈ startsNear t s ↔ i ∈ neighborhood t s := by simp [startsNear, List.mem_finRange]

private lemma length_startsNear (t : ℕ) (s : Finset (Fin n)) :
    (startsNear t s).length = (neighborhood t s).card := by
  have hn : (startsNear t s).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hn]
  congr 1
  ext i
  rw [List.mem_toFinset, mem_startsNear]

/- Enumerate precisely the legal short moves whose entire span lies in the neighborhood. -/
def movesNear (t : ℕ) (s : Finset (Fin n)) : List (ShortLocalMove n) :=
  (startsNear t s).flatMap fun i =>
    (atStart n i.val).filter fun m => decide (m.span ⊆ neighborhood t s)

lemma mem_movesNear {t : ℕ} {s : Finset (Fin n)} {m : ShortLocalMove n} :
    m ∈ movesNear t s ↔ Legal m ∧ ∀ i ∈ m.span, ∃ j ∈ s, Close t i j := by
  simp only [movesNear, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, mem_atStart_iff,
    mem_startsNear]
  constructor
  · rintro ⟨_, _, ⟨hl, _⟩, hs⟩
    exact ⟨hl, fun _ hi => mem_neighborhood.mp (hs hi)⟩
  · rintro ⟨hl, hs⟩
    exact ⟨m.lo, mem_neighborhood.mpr (hs _ m.lo_mem_span), ⟨hl, rfl⟩,
      fun _ hi => mem_neighborhood.mpr (hs _ hi)⟩

lemma length_movesNear_le (t : ℕ) (s : Finset (Fin n)) :
    (movesNear t s).length ≤ 3 * ((2 * t + 1) * s.card) := by
  have h (is : List (Fin n)) :
      (is.flatMap fun i =>
        (atStart n i.val).filter fun m => decide (m.span ⊆ neighborhood t s)).length ≤
        3 * is.length := by
    induction is with
    | nil => simp
    | cons i is ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hi := (List.length_filter_le (fun m : ShortLocalMove n =>
        decide (m.span ⊆ neighborhood t s)) (atStart n i.val)).trans (length_atStart_le_three n
          i.val)
      omega
  exact (h _).trans (by rw [length_startsNear]; exact Nat.mul_le_mul_left 3 (card_neighborhood_le
    t s))

/- Uniform fanout for both searches. Use `b = d` in the radius check and `b = d+r`
in the center search; the disagreement cutoff supplies the assumption on `s.card`. -/
lemma length_searchChoices_le {b d : ℕ} {s : Finset (Fin n)} (hb : b ≤ 2 * d)
    (hs : s.card ≤ 3 * b) : (movesNear (3 * b) s).length ≤ 3 * ((12 * d + 1) * (6 * d)) :=
  (length_movesNear_le _ _).trans (Nat.mul_le_mul_left 3 (Nat.mul_le_mul (by omega) (by omega)))

private lemma word_eq_true {x y : Perm (Fin n)} :
    ((permWord x) == (permWord y)) = true ↔ x = y := by
  rw [beq_iff_eq]
  exact ⟨fun h => permWord_injective n h, congrArg permWord⟩

/- Exact depth-limited enumeration under a fixed list of admissible moves. -/
def radiusDfs (moves : List (ShortLocalMove n)) (y : Perm (Fin n)) : ℕ → Perm (Fin n) → Bool
  | 0, x => permWord x == permWord y
  | d + 1, x =>
    (permWord x == permWord y) || moves.any fun m => radiusDfs moves y d (x * m.perm)

lemma radiusDfs_correct (moves : List (ShortLocalMove n)) (x y : Perm (Fin n)) (d : ℕ) :
    radiusDfs moves y d x = true ↔ Within (· ∈ moves) x y d := by
  induction d generalizing x with
  | zero => rw [radiusDfs, word_eq_true, within_zero_iff]
  | succ d ih =>
    rw [radiusDfs, Bool.or_eq_true, word_eq_true, List.any_eq_true, within_cons_iff]
    simp only [ih]

/- The exact radius check, using one neighborhood computed from its endpoints. -/
def radiusTest (d : ℕ) (x y : Perm (Fin n)) : Bool :=
  let s := disagreement x y
  if 3 * d < s.card then false else radiusDfs (movesNear (3 * d) s) y d x

lemma radiusTest_correct (d : ℕ) (x y : Perm (Fin n)) :
    radiusTest d x y = true ↔ Within Legal x y d := by
  by_cases h : 3 * d < (disagreement x y).card
  · simp only [radiusTest, h, ite_true, Bool.false_eq_true, false_iff]
    exact fun hw => Nat.not_lt_of_ge (card_disagreement_le hw) h
  · simp only [radiusTest, h, ite_false, radiusDfs_correct, Within]
    constructor
    · rintro ⟨ms, hlen, he, hmem⟩
      exact ⟨ms, hlen, he, fun m hm => (mem_movesNear.mp (hmem m hm)).1⟩
    · intro hw
      obtain ⟨ms, hlen, he, hl, hc⟩ := within_iff_local.mp hw
      exact ⟨ms, hlen, he, fun m hm => mem_movesNear.mpr ⟨hl m hm, hc m hm⟩⟩

/- Search from `x` with remaining budget `r`, using a failed row to select the branches. -/
def centerDfs (rows : List (Perm (Fin n))) (d : ℕ) : ℕ → Perm (Fin n) → Bool
  | 0, x => (rows.find? fun y => !(radiusTest d x y)).isNone
  | r + 1, x =>
    match rows.find? fun y => !(radiusTest d x y) with
    | none => true
    | some y =>
      let s := disagreement x y
      if 3 * (d + (r + 1)) < s.card then false
      else (movesNear (3 * (d + (r + 1))) s).any fun m => centerDfs rows d r (x * m.perm)

private lemma fits_of_no_bad {rows : List (Perm (Fin n))} {d : ℕ} {x : Perm (Fin n)}
    (h : (rows.find? fun y => !(radiusTest d x y)) = none) :
    ∀ y ∈ rows, Within Legal x y d := by
  intro y hy
  have he := List.find?_eq_none.mp h y hy
  exact (radiusTest_correct _ _ _).mp (by simpa using he)

private lemma bad_row {rows : List (Perm (Fin n))} {d : ℕ} {x y : Perm (Fin n)}
    (h : (rows.find? fun y' => !(radiusTest d x y')) = some y) :
    y ∈ rows ∧ ¬ Within Legal x y d := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have he := List.find?_some h
  exact fun hw => by simp [(radiusTest_correct _ _ _).mpr hw] at he

lemma centerDfs_correct (rows : List (Perm (Fin n))) (d r : ℕ) (x : Perm (Fin n)) :
    centerDfs rows d r x = true ↔
      ∃ c, Within Legal x c r ∧ ∀ y ∈ rows, Within Legal c y d := by
  induction r generalizing x with
  | zero =>
    rw [centerDfs]
    cases h : rows.find? (fun y => !(radiusTest d x y)) with
    | none =>
      simp only [Option.isNone_none, true_iff]
      exact ⟨x, within_zero_iff.mpr rfl, fits_of_no_bad h⟩
    | some y =>
      simp only [Option.isNone_some, Bool.false_eq_true, false_iff, not_exists]
      rintro c ⟨hxc, hc⟩
      have he := within_zero_iff.mp hxc
      subst c
      exact (bad_row h).2 (hc y (bad_row h).1)
  | succ r ih =>
    rw [centerDfs]
    cases h : rows.find? (fun y => !(radiusTest d x y)) with
    | none =>
      simp only [true_iff]
      exact ⟨x, within_cons_iff.mpr (Or.inl rfl), fits_of_no_bad h⟩
    | some y =>
      obtain ⟨hy, hbad⟩ := bad_row h
      by_cases hc : 3 * (d + (r + 1)) < (disagreement x y).card
      · simp only [hc, ite_true, Bool.false_eq_true, false_iff, not_exists]
        rintro c ⟨hxc, hf⟩
        have hle := card_disagreement_le (within_add hxc (hf y hy))
        exact Nat.not_lt_of_ge (by simpa only [Nat.add_comm] using hle) hc
      · simp only [hc, ite_false, List.any_eq_true, ih]
        constructor
        · rintro ⟨m, hm, c, hxc, hf⟩
          exact ⟨c, within_cons_iff.mpr (Or.inr ⟨m, (mem_movesNear.mp hm).1, hxc⟩), hf⟩
        · rintro ⟨c, hxc, hf⟩
          obtain ⟨m, hm, hspan, hnext⟩ := exists_branch_step hbad (hf y hy) hxc
          exact ⟨m, mem_movesNear.mpr ⟨hm, hspan⟩, c, by simpa using hnext, hf⟩

/- Solve a nonempty family of permutation rows, starting from its first row. -/
def solve (first : Perm (Fin n)) (rest : List (Perm (Fin n))) (d : ℕ) : Bool :=
  centerDfs (first :: rest) d d first

lemma solve_correct (first : Perm (Fin n)) (rest : List (Perm (Fin n))) (d : ℕ) :
    solve first rest d = true ↔ ∃ c : Perm (Fin n), ∀ y ∈ first :: rest,
      within (.moves .shortBlock) (permWord c) (permWord y) d = true := by
  unfold solve
  rw [centerDfs_correct]
  constructor
  · rintro ⟨c, _, hf⟩
    exact ⟨c, fun y hy => (within_legal_iff_source c y d).mp (hf y hy)⟩
  · rintro ⟨c, hc⟩
    have hf y hy := (within_legal_iff_source c y d).mpr (hc y hy)
    exact ⟨c, within_legal_symm (hf first List.mem_cons_self), hf⟩

end Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace
