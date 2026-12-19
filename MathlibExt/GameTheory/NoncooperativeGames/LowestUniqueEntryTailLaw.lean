/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # What the marginals of two contest entrants fail to reveal -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.LowestUniqueEntryTailLaw
open Finset

/-- **Winning chance of two coordinated entries against one opposing label.** Each of
three entrants uses a label in increasing order from zero to two. The entrant on the
lowest label used exactly once wins; unanimous entry awards nothing. The paired
entrants have joint law $w$, and the opponent chooses $k$ without seeing their draw.
A win by either paired entrant counts as a win for the pair.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, describes randomized
choices. The pair's joint draws and the contest are specified here. -/
def win (w : Fin 3 → Fin 3 → ℝ) (k : Fin 3) :=
  ∑ i,∑ j, if i≠j ∧ (k≠0 ∨ i=k ∨ j=k) then w i j else 0

/-- **The reported agreement of uniform entrants gives a sharp interval of guarantees.**
Both members of the pair use every label with probability one third. Their joint
law is otherwise unrestricted apart from a given probability $t∈[0,1]$ of choosing
the same label. The lowest winning chance across possible opposing choices can be
any value from $\max(0,2/3-2t)$ to $\min(2/3,1-t)$ inclusive, and no other one.
In particular zero and two thirds are both possible at the independent agreement
rate of one third, despite identical individual frequencies and agreement rates.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, gives the independent
choice convention. The dependence range for two coordinated entries is derived here. -/
theorem guarantees (t g : ℝ) (rangeT : t ∈ Set.Icc 0 1) :
    (∃ w : Fin 3 → Fin 3 → ℝ, (∀ i j, 0≤w i j) ∧ (∀ i, (∑ j, w i j)=1 / 3) ∧
      (∀ j, (∑ i, w i j)=1 / 3) ∧ (∑ i, w i i)=t ∧ IsLeast (Set.range (win w)) g) ↔
        max 0 (2 / 3 - 2 * t)≤g ∧ g≤min (2 / 3) (1 - t) := by
  classical
  have expand (f : Fin 3 → ℝ) : (∑ i, f i)=f 0 + (f 1 + f 2) := by simp [Fin.sum_univ_succ]
  have formula w (row : ∀ i, (∑ j, w i j)=(1 : ℝ) / 3) (col : ∀ j, (∑ i, w i j)=(1 : ℝ) / 3)
      (diag : (∑ i, w i i)=t) : IsLeast (Set.range (win w)) (min (2 / 3 - 2 * w 0 0) (1 - t)) := by
    have r := row 0; have s := row 1; have u := row 2; have c := col 0
    simp only [expand] at r s u c diag
    have one : win w 0=2 / 3 - 2 * w 0 0 := by norm_num [win, Fin.sum_univ_succ]; linarith
    have two : win w 1=1 - t := by norm_num [win, Fin.sum_univ_succ]; linarith
    have three : win w 2=1 - t := by norm_num [win, Fin.sum_univ_succ]; linarith
    constructor
    · rcases le_total (2 / 3 - 2 * w 0 0) (1 - t) with l|l
      · exact ⟨0, one.trans (min_eq_left l).symm⟩
      · exact ⟨1, two.trans (min_eq_right l).symm⟩
    · rintro v ⟨i, rfl⟩; fin_cases i
      · exact one.ge.trans' (min_le_left ..)
      · exact two.ge.trans' (min_le_right ..)
      · exact three.ge.trans' (min_le_right ..)
  constructor
  · rintro ⟨w, nn, row, col, d, least⟩; have e := least.unique (formula w row col d); rw [e]
    have add := row 0; simp only [expand] at add d
    have small : w 0 0≤1 / 3 := by linarith only [add, nn 0 1, nn 0 2]
    have below : w 0 0≤t := by linarith only [d, nn 1 1, nn 2 2]
    refine ⟨le_min ?_ ?_, min_le_min (by linarith only [nn 0 0]) le_rfl⟩
    · exact max_le (by linarith) (by linarith)
    · exact max_le (by linarith [rangeT.2]) (by linarith [rangeT.1])
  · rintro ⟨lo, hi⟩; obtain ⟨gn, gd⟩ := max_le_iff.mp lo; obtain ⟨gm, gt⟩ := le_min_iff.mp hi
    let a := (2 / 3 - g) / 2; let b := (1 / 3 - a) / 2; let c := (t - a) / 2; let d := 1 / 3 - b - c
    have an : 0≤a := by dsimp [a]; linarith
    have bn : 0≤b := by dsimp [b, a]; linarith
    have cn : 0≤c := by dsimp [c, a]; linarith
    have dn : 0≤d := by dsimp [d, c, b, a]; linarith
    let w : Fin 3 → Fin 3 → ℝ := ![![a, b, b],![b, c, d],![b, d, c]]
    have nn i j : 0≤w i j := by fin_cases i <;> fin_cases j <;> assumption
    have row i : (∑ j, w i j)=1 / 3 := by
      fin_cases i <;> norm_num [w, Fin.sum_univ_succ, b, c, d, a]
    have col j : (∑ i, w i j)=1 / 3 := by
      fin_cases j <;> norm_num [w, Fin.sum_univ_succ, b, c, d, a]
    have diag : (∑ i, w i i)=t := by norm_num [w, Fin.sum_univ_succ, c, a]
    refine ⟨w, nn, row, col, diag, ?_⟩
    have calcG : 2 / 3 - 2 * w 0 0=g := by change 2 / 3 - 2 * a=g; dsimp [a]; ring
    simpa only [calcG, min_eq_left gt] using formula w row col diag

end MathlibExt.GameTheory.LowestUniqueEntryTailLaw
