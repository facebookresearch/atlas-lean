/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Tagged motion under an unknown interval reversal

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed codewords and disagreements, pp. 132–134. Vadhan uses indexed words and coordinate
disagreements. The random reversal channel and the inverse from tag motion are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.RandomReversalTaggedMotion
open Finset

/-- **Mass moving one tagged site to another under one interval reversal.**
For positions $i<j$, the segment must have endpoint sum $i+j$ and contain both sites. Sum
the probabilities of those segments, taking entries outside the word to be zero. This is
an off-diagonal observation, so identity operations never enter the sum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed codewords and disagreements, pp. 132–134. Vadhan uses codewords with indexed
positions. This one-reversal tag-motion observable is defined here. -/
def move (w : ℕ → ℕ → ℝ) (i j : ℕ) := ∑ d ∈ range (i+1),w (i-d) (j+d)

/-- **The next outer tag reading extracts the mass of an exact reversal.**
For a length-$n$ word take one candidate reading for each increasing pair of sites. Extend
it by zero at right endpoints outside the word. All off-diagonal tag readings are feasible
exactly when their outer differences are nonnegative and sum to at most one. These
differences identify every nontrivial interval. The leftover probability fixes only the
total of all identity operations, including singleton reversals and doing nothing.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed codewords and disagreements, pp. 132–134. Vadhan compares finite words coordinate
by coordinate. The tagged reversal model and its complete off-diagonal feasibility test are
proved here. -/
theorem inverse (n : ℕ) (T : ℕ → ℕ → ℝ) (out : ∀ i j, n ≤ j → T i j = 0) :
    let M := fun (F : ℕ → ℕ → ℝ) i j ↦ F i j-(if i=0 then 0 else F (i-1) (j+1))
    let total := fun w : ℕ → ℕ → ℝ ↦ ∑ j ∈ range n,∑ i ∈ range j,w i j
    let ok := fun w ↦ (∀ i j,i < j → j < n → 0 ≤ w i j) ∧
      (∀ i j,i < j → n ≤ j → w i j=0) ∧ total w ≤ 1
    (∀ w i j,M (move w) i j=w i j) ∧
      ((∃ w,ok w ∧ ∀ i j,i < j → move w i j=T i j) ↔
        (∀ i j,i < j → j < n → 0 ≤ M T i j) ∧ total (M T) ≤ 1) ∧
      ∀ u v, (∀ i j,i < j → move u i j=move v i j) ↔ ∀ i j,i < j → u i j=v i j := by
  classical
  intro M total ok
  have base w j : move w 0 j=w 0 j := by simp [move]
  have step (w : ℕ → ℕ → ℝ) i j : move w (i+1) j=w (i+1) j+move w i (j+1) := by
    dsimp only [move]; rw [sum_range_succ',add_comm]; simp only [Nat.sub_zero,Nat.add_zero]
    congr 1; apply sum_congr rfl; intro d _; congr 1 <;> omega
  have left w i j : M (move w) i j=w i j := by cases i <;> simp [M,base,step]
  have right (F : ℕ → ℕ → ℝ) i j : move (M F) i j=F i j := by
    induction i generalizing j with
    | zero => simp [base,M]
    | succ i h => rw [step,h]; simp [M]
  have ext' (u v : ℕ → ℕ → ℝ) :
      (∀ i j,i < j → move u i j=move v i j) ↔ ∀ i j,i < j → u i j=v i j := by
    constructor
    · intro h i j lt; rw [← left u i j,← left v i j]; dsimp only [M]; rw [h i j lt]
      by_cases z : i=0; · simp [z]
      simp [z,h (i-1) (j+1) (by omega)]
    · intro h i j lt; apply sum_congr rfl; intro d _; exact h _ _ (by omega)
  refine ⟨left,⟨?_,?_⟩,ext'⟩
  · rintro ⟨w,h,eq⟩
    have same := (ext' w (M T)).mp (fun i j lt ↦ (eq i j lt).trans (right T i j).symm)
    refine ⟨fun i j lt cap ↦ same i j lt ▸ h.1 i j lt cap,?_⟩
    have mass : total w=total (M T) := by
      apply sum_congr rfl; intro j _; apply sum_congr rfl; intro i hi
      exact same _ _ (mem_range.mp hi)
    rw [← mass]; exact h.2.2
  · rintro ⟨non,budget⟩; refine ⟨M T,⟨non,?_,budget⟩,fun i j _ ↦ right T i j⟩
    intro i j _ cap; dsimp only [M]; rw [out _ _ cap]
    split_ifs <;> simp [out _ _ (by omega : n ≤ j+1)]

end MathlibExt.InformationTheory.RandomReversalTaggedMotion
