/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.BottomRankUnionSketches
import Mathlib.Tactic

/-!
# Exhaustive capacity-two union sketches

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.3, pp. 66–67, concerns static hashing. The finite-ranking
histogram and the need to resample the merged common keys are checked here.
-/

open Finset Equiv Cslib.Algorithms.BottomRankUnionSketches

namespace CslibTest.Algorithms.BottomRankUnionSketches

/-- **Four union keys, two marked and capacity two.**
All 24 rankings on four keys give counts $(4,16,4)$ for zero, one and two hits.
The flagged fraction has mean $1/2$ and variance $1/12$. Separately, two size-two local
sketches can both contain a common key which the merged sketch discards.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.6, Problem 3.6, pp. 75–76, concerns a different stream statistic.
These checks are exact computations on bottom-rank samples, not a result of the exercise. -/
public theorem capacity_two :
    let A : Finset (Fin 4) := {0, 1, 2}
    let B : Finset (Fin 4) := {1, 2, 3}
    let c j := (univ.filter fun σ : Perm (Fin 4) ↦ hits σ 2 A B = j).card
    let est (σ : Perm (Fin 4)) := (hits σ 2 A B : ℝ) / 2
    c 0 = 4 ∧ c 1 = 16 ∧ c 2 = 4 ∧ (∑ σ, est σ) / 24 = 1 / 2 ∧
    (∑ σ, (est σ - 1 / 2) ^ 2) / 24 = 1 / 12 ∧
    bottom (1 : Perm (Fin 4)) 2 {0, 2} ∩ bottom 1 2 {1, 2} = {2} ∧
    hits (1 : Perm (Fin 4)) 2 {0, 2} {1, 2} = 0 := by
  intro A B c est; refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_,
    by decide +kernel, by decide +kernel⟩ <;>
    have h := accuracy A B 2 (by decide) (by decide) <;>
    norm_num [show (A ∪ B).card = 4 by decide, show (A ∩ B).card = 2 by decide,
      Fintype.card_perm, Nat.factorial, est] at h ⊢ <;> tauto

/-- **The estimator on small inputs.**
With the identity ranking, $A=\{0,2\}$ and $B=\{1,2\}$, the estimate computed from the two
capacity-$k$ sketches is $0$ for $k=2$, $1/3$ (the actual sample size is three, not five)
for $k=5$, and $0$ for $k=0$. Two empty inputs give $0$. For $A=B=\{0\}$ in a two-key
universe with capacity one, the flagged fraction has variance zero over all rankings. -/
public theorem estimate_small :
    let A : Finset (Fin 3) := {0, 2}
    let B : Finset (Fin 3) := {1, 2}
    let one : Perm (Fin 3) := 1
    estimate one 2 (bottom one 2 A) (bottom one 2 B) = 0 ∧
    estimate one 5 (bottom one 5 A) (bottom one 5 B) = 1 / 3 ∧
    estimate one 0 (bottom one 0 A) (bottom one 0 B) = 0 ∧
    estimate one 2 (bottom one 2 ∅) (bottom one 2 ∅) = 0 ∧
    (∑ σ : Perm (Fin 2), ((hits σ 1 {0} {0} : ℝ) / 1 - 1 / 1) ^ 2) /
      (Fintype.card (Perm (Fin 2)) : ℝ) = 0 := by
  intro A B one
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have h := (accuracy ({0} : Finset (Fin 2)) {0} 1 (by decide) (by decide)).2
  norm_num at h ⊢
  exact h

end CslibTest.Algorithms.BottomRankUnionSketches
