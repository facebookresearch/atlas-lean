/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.GameTheory.SlowANimAllButOne
import MathlibExt.GameTheory.SlowANimGeneralReduction
import MathlibExt.GameTheory.SlowANimPlayableGraph

/-! # Tests for the P-positions of Slow A-Nim played on all but one stack -/

open MetaMathlibExt

-- Reduced positions of Slow {2}-Nim on three stacks, by the NIRB criterion.
private theorem reduced_three (p : Fin 3 → ℕ) (h : 2 * Finset.univ.sup p ≤ ∑ i, p i) :
    SlowANimReduced {3 - 1} p :=
  (slowANimReduced_iff_nirb 3 {3 - 1} (by decide) (by decide) p).2 (by simpa using h)

-- The outcome in ordinary Slow {2}-Nim of a reduced position, read off the pattern.
private theorem isP_three_iff (p : Fin 3 → ℕ) (hp : SlowANimReduced {3 - 1} p) :
    SlowANimIsP {3 - 1} p ↔
      ((∑ i, p i) % 4 < 1 ∧ (Finset.univ.filter fun i => Odd (p i)).card ≤ (∑ i, p i) % 4) ∨
        ((∑ i, p i) % 4 = 1 ∧ (Finset.univ.filter fun i => Odd (p i)).card % 2 = 1) ∨
        (1 < (∑ i, p i) % 4 ∧ (∑ i, p i) % 4 < 3 ∧
          (Finset.univ.filter fun i => Odd (p i)).card ≤ 2 - (∑ i, p i) % 4) :=
  (slowANimReduced_mem_pPositions_n_sub_one_iff 3 (by decide)
    (slowANimReducedGraph_isPPositionSet 3 {3 - 1} (by decide)) ⟨p, hp⟩).2

-- `s = n - 2` with every stack odd is a P-position. Its option `(2, 2, 3)` needs no reduction:
-- the source's possible exception `(k - 1, n) ↦ (2k - 2, 0)` does not occur.
example : SlowANimIsP {3 - 1} (![3, 3, 3] : Fin 3 → ℕ) :=
  (isP_three_iff _ (reduced_three _ (by decide))).2 (by decide)

example : SlowANimReduced {3 - 1} (![2, 2, 3] : Fin 3 → ℕ) ∧
    ¬ SlowANimIsP {3 - 1} (![2, 2, 3] : Fin 3 → ℕ) :=
  ⟨reduced_three _ (by decide), fun h => by
    have := (isP_three_iff _ (reduced_three _ (by decide))).1 h
    revert this
    decide⟩

-- The first part of the pattern (`s < n - 2`; here `s = 0` and `o = 0`) and the third
-- (`n - 2 < s < 2n - 3`; here `s = 2` and `o = 0`).
example : SlowANimIsP {3 - 1} (![2, 0, 2] : Fin 3 → ℕ) ∧
    SlowANimIsP {3 - 1} (![2, 2, 2] : Fin 3 → ℕ) :=
  ⟨(isP_three_iff _ (reduced_three _ (by decide))).2 (by decide),
    (isP_three_iff _ (reduced_three _ (by decide))).2 (by decide)⟩

-- Example 1 of the source: the reduced position `(1, 1, 2)`, with `s = 0` and two odd stacks,
-- is an N-position, and so is `(0, 1, 1)` (`s = 2`, `o = 2`).
example : ¬ SlowANimIsP {3 - 1} (![1, 1, 2] : Fin 3 → ℕ) ∧
    ¬ SlowANimIsP {3 - 1} (![0, 1, 1] : Fin 3 → ℕ) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (isP_three_iff _ (reduced_three _ (by decide))).1 h
    revert this
    decide
  · have := (isP_three_iff _ (reduced_three _ (by decide))).1 h
    revert this
    decide

-- Reduced positions of Slow {3}-Nim on four stacks, and their outcomes, read off the pattern.
private theorem reduced_four (p : Fin 4 → ℕ) (h : 3 * Finset.univ.sup p ≤ ∑ i, p i) :
    SlowANimReduced {4 - 1} p :=
  (slowANimReduced_iff_nirb 4 {4 - 1} (by decide) (by decide) p).2 (by simpa using h)

private theorem isP_four_iff (p : Fin 4 → ℕ) (hp : SlowANimReduced {4 - 1} p) :
    SlowANimIsP {4 - 1} p ↔
      ((∑ i, p i) % 6 < 2 ∧ (Finset.univ.filter fun i => Odd (p i)).card ≤ (∑ i, p i) % 6) ∨
        ((∑ i, p i) % 6 = 2 ∧ (Finset.univ.filter fun i => Odd (p i)).card % 2 = 0) ∨
        (2 < (∑ i, p i) % 6 ∧ (∑ i, p i) % 6 < 5 ∧
          (Finset.univ.filter fun i => Odd (p i)).card ≤ 4 - (∑ i, p i) % 6) :=
  (slowANimReduced_mem_pPositions_n_sub_one_iff 4 (by decide)
    (slowANimReducedGraph_isPPositionSet 4 {4 - 1} (by decide)) ⟨p, hp⟩).2

-- On four stacks, `(2, 2, 2, 2)` (`s = n - 2`) is a P-position: playing on three stacks
-- needs reduction, to `(1, 1, 1, 1)`, with `s = 4` and four odd stacks, outside the pattern.
-- `(1, 1, 1, 1)` is an N-position: each of its options reduces to the empty position.
example : SlowANimIsP {4 - 1} (![2, 2, 2, 2] : Fin 4 → ℕ) ∧
    ¬ SlowANimIsP {4 - 1} (![1, 1, 1, 1] : Fin 4 → ℕ) := by
  refine ⟨(isP_four_iff _ (reduced_four _ (by decide))).2 (by decide), fun h => ?_⟩
  have := (isP_four_iff _ (reduced_four _ (by decide))).1 h
  revert this
  decide

-- The option of `(2, 2, 2, 2)` that omits the last stack needs reduction; its reduction has
-- residue `s' = s + k - 1 = 4` and `o' = n - o = 4` odd stacks.
example (s' o' : ℕ)
    (hs' : (∑ i, slowANimReduction {4 - 1}
      (slowANimAfter (![2, 2, 2, 2] : Fin 4 → ℕ) {0, 1, 2}) i) % (2 * (4 - 1)) = s')
    (ho' : (Finset.univ.filter fun i => Odd (slowANimReduction {4 - 1}
      (slowANimAfter (![2, 2, 2, 2] : Fin 4 → ℕ) {0, 1, 2}) i)).card = o') :
    s' = 4 ∧ o' = 4 := by
  rcases slowANim_n_sub_one_option_cases (by decide) (reduced_four _ (by decide)) (by decide)
      (by decide) (j := 3) (by decide)
      (by decide : (∑ i, (![2, 2, 2, 2] : Fin 4 → ℕ) i) % (2 * (4 - 1)) = 2)
      (by decide : (Finset.univ.filter fun i => Odd ((![2, 2, 2, 2] : Fin 4 → ℕ) i)).card = 0)
      rfl hs' ho' with ⟨hred, -⟩ | ⟨-, -, -, -, hne, -⟩
  · exact absurd hred (by
      rw [slowANimReduced_iff_nirb 4 {4 - 1} (by decide) (by decide)]
      decide)
  · obtain ⟨ho, hs, -⟩ := hne (by decide) (by decide)
    exact ⟨hs (by decide), ho⟩

-- A reduced position of Slow {3}-Nim on four stacks with two empty stacks is empty.
example (p : Fin 4 → ℕ) (hp : SlowANimReduced {4 - 1} p) (h0 : p 0 = 0) (h1 : p 1 = 0)
    (i : Fin 4) : p i = 0 := by
  by_contra hi
  have := slowANim_n_sub_one_one_le_of_eq_zero (by decide) hp ⟨i, by omega⟩ h0
    (i := 1) (by decide)
  omega

-- The kernel itself: the reduced position `(1, 1, 2)` on three stacks, outside the pattern, has a
-- move of the playable graph into it.
example : ∃ y : {p : Fin 3 → ℕ // SlowANimReduced {3 - 1} p},
    SlowANimReducedGraphMove {3 - 1} ⟨![1, 1, 2], reduced_three _ (by decide)⟩ y ∧
      ((∑ i, y.1 i) % 4 < 1 ∧ (Finset.univ.filter fun i => Odd (y.1 i)).card ≤ (∑ i, y.1 i) % 4 ∨
        (∑ i, y.1 i) % 4 = 1 ∧ (Finset.univ.filter fun i => Odd (y.1 i)).card % 2 = 1 ∨
        1 < (∑ i, y.1 i) % 4 ∧ (∑ i, y.1 i) % 4 < 3 ∧
          (Finset.univ.filter fun i => Odd (y.1 i)).card ≤ 2 - (∑ i, y.1 i) % 4) :=
  (slowANimReduced_n_sub_one_isPPositionSet 3 (by decide)).2 _ (by decide)

-- With two stacks every position is reduced, `s = 0` is the middle row `s = n - 2`, and the
-- pattern is an even total.
example {P : Set {p : Fin 2 → ℕ // SlowANimReduced {2 - 1} p}}
    (hP : IsPPositionSet (SlowANimReducedGraphMove {2 - 1}) P)
    (q : {p : Fin 2 → ℕ // SlowANimReduced {2 - 1} p}) :
    q ∈ P ↔ (∑ i, q.1 i) % 2 = 0 := by
  obtain ⟨hpar, hiff⟩ := slowANimReduced_mem_pPositions_n_sub_one_iff 2 le_rfl hP q
  rw [hiff]
  omega

-- The empty position is in the pattern for every `n ≥ 2`.
example (n : ℕ) (hn : 2 ≤ n) :
    (⟨fun _ => 0, slowANimReduced_zero {n - 1}⟩ : {p : Fin n → ℕ // SlowANimReduced {n - 1} p}) ∈
      {q : {p : Fin n → ℕ // SlowANimReduced {n - 1} p} |
        let s := (∑ i, q.1 i) % (2 * (n - 1))
        let o := (Finset.univ.filter fun i => Odd (q.1 i)).card
        (s < n - 2 ∧ o ≤ s) ∨ (s = n - 2 ∧ o % 2 = n % 2) ∨
          (n - 2 < s ∧ s < 2 * (n - 1) - 1 ∧ o ≤ 2 * (n - 2) - s)} := by
  simp only [Set.mem_ofPred_eq, Finset.sum_const_zero, Nat.zero_mod]
  simp
  omega

-- Reduction is idempotent, and the playable graph has no loops.
example {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n) (p : Fin n → ℕ) :
    slowANimReduction A (slowANimReduction A p) = slowANimReduction A p :=
  slowANimReduction_eq_self_of_reduced (slowANimReduced_slowANimReduction hA p)

example {n : ℕ} (A : Finset ℕ) (x : {p : Fin n → ℕ // SlowANimReduced A p}) :
    ¬ SlowANimReducedGraphMove A x x :=
  (slowANimReducedGraphMove_wellFounded A).irrefl.irrefl x
