/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PrincessRosesTwoPiles
public import MathlibExt.GameTheory.PrincessRosesHelper
public import MathlibExt.GameTheory.PrincessRosesHelperValueOne
public import MathlibExt.GameTheory.PrincessRosesHelperValueTwo
public import MathlibExt.GameTheory.PrincessRosesHelperValueThree
public import MathlibExt.GameTheory.PrincessRosesHelperValueFour
public import MathlibExt.GameTheory.PrincessRosesHelperValueFive
public import MathlibExt.GameTheory.PrincessRosesHelperValueSixSeven
public import MathlibExt.GameTheory.PrincessRosesHelperRegionL
public import MathlibExt.GameTheory.PrincessRosesHelperRegionR
public import MathlibExt.GameTheory.PrincessRosesHelperRegionD
public import MathlibExt.GameTheory.SpragueGrundyZero
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.GameTheory.SlowANim
public import MathlibExt.GameTheory.SlowANimAllButOne
public import MathlibExt.GameTheory.SlowANimAllOrAllButOne
public import MathlibExt.GameTheory.SlowANimEvenParity
public import MathlibExt.GameTheory.SlowANimGeneralReduction
public import MathlibExt.GameTheory.SlowANimParity
public import MathlibExt.GameTheory.SlowANimReducedMin
public import MathlibExt.GameTheory.SlowANimReductionCap
public import MathlibExt.GameTheory.SlowANimReducedOptions
public import MathlibExt.GameTheory.SlowANimReductionOutcome
public import MathlibExt.GameTheory.SlowANimThreeStacks
public import MathlibExt.Combinatorics.SlowANimIsPPositionSetExtend
public import MathlibExt.GameTheory.SlowANimFourStacks
public import MathlibExt.GameTheory.SlowANimFiveStacks
public import MathlibExt.GameTheory.SlowANimPlayableGraph
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
public import MathlibExt.GameTheory.PrincessRosesThreePiles
public import MathlibExt.GameTheory.PrincessRosesFivePiles

/-!
# Sprague–Grundy values for Friedman's 4-pile Princess and the Roses paper

Apart from four small facts it proves itself (below), the statements of Friedman's paper collected
in this module are proved in `MathlibExt`. Importing this module imports the modules that prove
them, so they keep their names for its importers: the general Sprague–Grundy facts the paper quotes
(`MathlibExt.GameTheory.SpragueGrundy` and `MathlibExt.GameTheory.SpragueGrundyZero`); the
Sprague–Grundy values of the Princess and the Roses game (P&R) on two and three piles and Lim's
description of its P-positions on five piles (`MathlibExt.GameTheory.PrincessRosesTwoPiles`,
`…ThreePiles` and `…FivePiles`); the results that reduce P&R on four piles to simplified P&R and to
the three-coordinate P&R Helper game (`MathlibExt.GameTheory.PrincessAndRosesSimplification` and
`MathlibExt.GameTheory.PrincessRosesHelper`); and Theorem 13, the Sprague–Grundy values of P&R
Helper (`MathlibExt.GameTheory.PrincessRosesHelper`, `…PrincessRosesHelperValueOne` to
`…PrincessRosesHelperValueSixSeven`, and `…PrincessRosesHelperRegionL`, `…RegionR` and `…RegionD`).
They are stated over `MetaMathlibExt.SpragueGrundy.ImpartialGame`, and the Sprague–Grundy value of
`G` is the paper's definition: the `n` with `G` equivalent to the Nim heap `*n` (Theorem 3, proved
in MathlibExt as `SpragueGrundy.sprague_grundy`).

The module itself proves four small facts about these games: which positions are the options of
a P&R position (P&R removes one object from one pile, or one object from each of two piles; it is
Slow`A`-Nim `SN(k, {1, 2})` of `MathlibExt.GameTheory.SlowANim`, which
`WantedExt.Combinatorics.SlowANimWanted` re-exports), that `(1, 1)` moves to `(0, 0)` in two-pile
P&R, a terminal position of simplified P&R, and the options of two small P&R Helper positions.
-/
namespace MetaMathlibExt

@[expose] public section

open SpragueGrundy

/-! ### The Princess and the Roses game -/

/-- **Options in Princess and the Roses.** Let $p$ and $q$ be positions of Slow$A$-Nim on $k$
stacks with $A = \{1, 2\}$, which is the Princess and the Roses game. Then $q$ is an option of
$p$ if and only if there are stacks $i \le j$ with $p_i \ge 1$ and $p_j \ge 1$ such that
$q_l = p_l - 1$ for $l \in \{i, j\}$ and $q_l = p_l$ for every other stack $l$; that is, $q$
removes one token from stack $i$ when $i = j$, and one token from each of stacks $i$ and $j$
otherwise.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Section 2.1. -/
public theorem mem_slowANimMoves_one_two {k : ℕ} {p q : Fin k → ℕ} :
    q ∈ slowANimMoves {1, 2} p ↔
      ∃ i j : Fin k, i ≤ j ∧ 0 < p i ∧ 0 < p j ∧
        q = fun l => if l = i ∨ l = j then p l - 1 else p l := by
  simp only [slowANimMoves, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨S, ⟨-, hcard, hp⟩, rfl⟩
    rcases hcard with h1 | h2
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      have hi := hp i (Finset.mem_singleton_self i)
      refine ⟨i, i, le_rfl, hi, hi, ?_⟩
      funext l
      simp [slowANimAfter]
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
      have hx := hp x (by simp)
      have hy := hp y (by simp)
      rcases lt_or_gt_of_ne hxy with h | h
      · refine ⟨x, y, h.le, hx, hy, ?_⟩
        funext l
        simp [slowANimAfter]
      · refine ⟨y, x, h.le, hy, hx, ?_⟩
        funext l
        simp [slowANimAfter, or_comm]
  · rintro ⟨i, j, hij, hi, hj, rfl⟩
    refine ⟨{i, j}, ⟨⟨i, by simp⟩, ?_, ?_⟩, ?_⟩
    · rcases eq_or_ne i j with rfl | h
      · simp
      · simp [Finset.card_pair h]
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact hi
      · rw [Finset.mem_singleton.mp hl]
        exact hj
    · funext l
      simp [slowANimAfter]

/-- **In two-pile Princess and the Roses, $(1, 1)$ moves to $(0, 0)$.** In the Princess and the
Roses game on two piles, $(0, 0)$ is an option of the position $(1, 1)$: one may take one object
from each pile.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Section 2.1. -/
public theorem zero_zero_mem_princessRoses_moves_one_one :
    ![0, 0] ∈ (princessRoses ![1, 1]).moves ![1, 1] := by
  refine mem_slowANimMoves_one_two.mpr ⟨0, 1, by decide, by decide, by decide, ?_⟩
  funext l
  fin_cases l <;> rfl

/-! ### Simplified P&R -/

/-- **A terminal position of simplified P&R.** In simplified Princess and the Roses, the
position $(3, 3, 3, 0)$ has no options.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Section 3.1. -/
public theorem simplifiedPrincessRosesMoves_three_three_three_zero :
    simplifiedPrincessRosesMoves (3, 3, 3, 0) = ∅ := by
  decide

/-! ### The P&R Helper game -/

/-- **Small P&R Helper positions.** In the P&R Helper game, the position $(0, 0, 0)$ has no
options, and the options of $(1, 1, 1)$ are exactly $(0, 0, 0)$ and $(0, 1, 1)$.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Section 3.1. -/
public theorem princessRosesHelperMoves_small :
    princessRosesHelperMoves (0, 0, 0) = ∅ ∧
      princessRosesHelperMoves (1, 1, 1) = {(0, 0, 0), (0, 1, 1)} := by
  decide

end

end MetaMathlibExt
