/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.GameTheory.SlowANimAllOrAllButOne
import MathlibExt.GameTheory.SlowANimAllButOne
import MathlibExt.GameTheory.SlowANimGeneralReduction
import MathlibExt.GameTheory.SlowANimPlayableGraph

/-! # Tests for the P-positions of Slow A-Nim played on all stacks or all but one -/

open MetaMathlibExt

-- Reduced positions of Slow {3, 4}-Nim on four stacks, by the NIRB criterion.
private theorem reduced_four (p : Fin 4 → ℕ) (h : 3 * Finset.univ.sup p ≤ ∑ i, p i) :
    SlowANimReduced {4 - 1, 4} p :=
  (slowANimReduced_iff_nirb 4 {4 - 1, 4} (by decide) (by decide) p).2 (by simpa using h)

-- The outcome in ordinary Slow {3, 4}-Nim of a reduced position, read off the pattern.
private theorem isP_four_iff (p : Fin 4 → ℕ) (hp : SlowANimReduced {4 - 1, 4} p) :
    SlowANimIsP {4 - 1, 4} p ↔
      ((∑ i, p i) % 6 < 2 ∧ (Finset.univ.filter fun i => Odd (p i)).card ≤ (∑ i, p i) % 6) ∨
        ((∑ i, p i) % 6 = 2 ∧ (Finset.univ.filter fun i => Odd (p i)).card % 2 = 0 ∧
          (Finset.univ.filter fun i => Odd (p i)).card ≠ 4) ∨
        (2 < (∑ i, p i) % 6 ∧ (∑ i, p i) % 6 < 5 ∧
          (Finset.univ.filter fun i => Odd (p i)).card ≤ 4 - (∑ i, p i) % 6) :=
  (slowANimReduced_mem_pPositions_n_sub_one_n_iff 4 (by decide)
    (slowANimReducedGraph_isPPositionSet 4 {4 - 1, 4} (by decide)) ⟨p, hp⟩).2

-- `(5, 5, 5, 5)`, with `s = 20 % 6 = n - 2` and every stack odd, is a P-position of Slow {3}-Nim
-- but not of Slow {3, 4}-Nim, where playing on all stacks leads to `(4, 4, 4, 4)`;
-- `(2, 2, 2, 2)` (`s = n - 2`, `o = 0`) stays a P-position.
example : ¬ SlowANimIsP {4 - 1, 4} (![5, 5, 5, 5] : Fin 4 → ℕ) ∧
    SlowANimIsP {4 - 1, 4} (![2, 2, 2, 2] : Fin 4 → ℕ) := by
  refine ⟨fun h => ?_, (isP_four_iff _ (reduced_four _ (by decide))).2 (by decide)⟩
  have := (isP_four_iff _ (reduced_four _ (by decide))).1 h
  revert this
  decide

private theorem fives_reduced : SlowANimReduced {4 - 1} (![5, 5, 5, 5] : Fin 4 → ℕ) :=
  (slowANimReduced_iff_nirb 4 {4 - 1} (by decide) (by decide) _).2 (by decide)

example : SlowANimIsP {4 - 1} (![5, 5, 5, 5] : Fin 4 → ℕ) :=
  ((slowANimReduced_mem_pPositions_n_sub_one_iff 4 (by decide)
    (slowANimReducedGraph_isPPositionSet 4 {4 - 1} (by decide)) ⟨_, fives_reduced⟩).2).2
    (by decide)

-- `(2, 3, 3, 3)`, with `s = 11 % 6 = 5 = 2n - 3`, is an N-position, and `(1, 2, 2, 2)`
-- (`s = 1`, `o = 1`) is a P-position.
example : ¬ SlowANimIsP {4 - 1, 4} (![2, 3, 3, 3] : Fin 4 → ℕ) ∧
    SlowANimIsP {4 - 1, 4} (![1, 2, 2, 2] : Fin 4 → ℕ) := by
  refine ⟨fun h => ?_, (isP_four_iff _ (reduced_four _ (by decide))).2 (by decide)⟩
  have := (isP_four_iff _ (reduced_four _ (by decide))).1 h
  revert this
  decide

-- With two stacks, `A = {1, 2}`: the P-positions are those with an even total and not both
-- stacks odd.
example {P : Set {p : Fin 2 → ℕ // SlowANimReduced {2 - 1, 2} p}}
    (hP : IsPPositionSet (SlowANimReducedGraphMove {2 - 1, 2}) P)
    (q : {p : Fin 2 → ℕ // SlowANimReduced {2 - 1, 2} p}) :
    q ∈ P ↔ (∑ i, q.1 i) % 2 = 0 ∧ (Finset.univ.filter fun i => Odd (q.1 i)).card ≠ 2 := by
  obtain ⟨hpar, hiff⟩ := slowANimReduced_mem_pPositions_n_sub_one_n_iff 2 le_rfl hP q
  rw [hiff]
  omega

-- The two games have the same reduced positions and reductions, and a move of Slow {3, 4}-Nim
-- plays on three stacks or on all four.
example (p : Fin 4 → ℕ) : SlowANimReduced {4 - 1, 4} p ↔ SlowANimReduced {4 - 1} p :=
  slowANimReduced_n_sub_one_n_iff (by decide) p

example : slowANimReduction {4 - 1, 4} (![1, 2, 5, 6] : Fin 4 → ℕ) =
    slowANimReduction {4 - 1} (![1, 2, 5, 6] : Fin 4 → ℕ) :=
  slowANimReduction_n_sub_one_n (by decide) _

example (p : Fin 4 → ℕ) (hp : ∀ i, 1 ≤ p i) :
    slowANimAfter p Finset.univ ∈ slowANimMoves {4 - 1, 4} p :=
  (mem_slowANimMoves_n_sub_one_n_iff (by decide)).2 (Or.inr ⟨hp, rfl⟩)

-- Pulling back a set of P-positions along a surjection.
example {R : ℕ → ℕ → Prop} {P : Set ℕ} (hP : IsPPositionSet R P) :
    IsPPositionSet (fun x y : ℕ × Unit => R x.1 y.1) (Prod.fst ⁻¹' P) :=
  hP.preimage fun n => ⟨(n, ()), rfl⟩
