/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Confusion under repeated single-symbol duplication

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan treats ordinary symbol
substitutions in words of equal length. Single-symbol duplications preserve run order rather than
length; the reachability and budget formulas are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SingleSymbolDuplicationCones
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Increment a run.** In run-length coordinates a nonempty constant-symbol run is
encoded by its length minus one. Duplicating a single symbol adds one at the selected run
and leaves the ordered run labels unchanged. The encoding avoids zero-length runs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. The book models substitutions on
fixed-length words. This operation instead inserts a copy adjacent to the symbol copied. -/
def bump (x : I → ℕ) (i j : I) := if j=i then x j+1 else x j

/-- **Apply a finite duplication script.** Each entry selects one run of the same fixed
skeleton, so the indices of other runs are stable throughout the script. Several choices
of a symbol within the same run give the identical increment.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan defines Hamming decoding for
equal-length words. The run-indexed duplication script is the local channel model. -/
def applyScript (x : I → ℕ) (L : List I) := L.foldl bump x

/-- **Exact reachability and script length.** On a common finite ordered run skeleton,
a target is reachable by single-symbol duplications iff every run grows weakly. Every
successful script spends exactly the increase in total length. No condition on the number
of runs other than finiteness is needed for this coordinate characterization.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. The source compares substitution
balls. This reachability proof uses run multiplicities instead. -/
theorem reach (x z : I → ℕ) :
    ((∃ L, applyScript x L=z) ↔ ∀ i, x i ≤ z i) ∧
      ∀ L, applyScript x L=z → L.length+(∑ i,x i)=∑ i,z i := by
  have per (L : List I) (v : I → ℕ) (i : I) : applyScript v L i=v i+L.count i := by
    induction L generalizing v with
    | nil => simp [applyScript]
    | cons j L ih =>
      change applyScript (bump v j) L i = _; rw [ih]; by_cases eq : j=i
      · subst j; simp [bump]; omega
      · simp [bump,eq,Ne.symm eq]
  have rep (U : Finset I) : ∃ L : List I, ∀ i, L.count i = if i ∈ U then z i-x i else 0 := by
    induction U using Finset.induction_on with
    | empty => exact ⟨[],by simp⟩
    | @insert j U hj ih =>
      obtain ⟨L,h⟩ := ih; refine ⟨List.replicate (z j-x j) j ++ L,?_⟩
      intro i; by_cases eq : i=j
      · subst i; simp [h,hj]
      · simp [List.count_replicate,h,eq,Ne.symm eq]
  have total (L : List I) : (∑ i, L.count i)=L.length := by
    induction L with
    | nil => simp
    | cons j L ih => simp [List.count_cons,beq_iff_eq,sum_add_distrib,ih]
  constructor
  · constructor
    · rintro ⟨L,rfl⟩ i; rw [per]; omega
    · intro le; obtain ⟨L,h⟩ := rep univ; refine ⟨L,?_⟩; funext i
      rw [per,h]; simp only [mem_univ,ite_true]; have := le i; omega
  · rintro L rfl; simp_rw [per,sum_add_distrib,total]; omega

/-- **Least common descendant and separate budgets.** For parents on one common run
skeleton, the least common descendant takes the larger run length at each index. Two
bounded duplication cones overlap precisely when this target's two total length increases
fit the respective budgets. Distinct skeletons cannot meet under single-symbol duplication;
the statement below works within one skeleton, not for multiletter tandem duplications.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Proposition 5.5 treats common
received words under substitutions. The exact asymmetric duplication budgets are derived here. -/
theorem overlap (x y : I → ℕ) (a b : ℕ) :
    (∃ L M : List I, L.length ≤ a ∧ M.length ≤ b ∧ applyScript x L=applyScript y M) ↔
      (∑ i, (y i-x i)) ≤ a ∧ (∑ i, (x i-y i)) ≤ b := by
  let z := fun i ↦ max (x i) (y i)
  have calcX : (∑ i,z i) = (∑ i,x i)+(∑ i,(y i-x i)) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro i _; dsimp [z]; omega
  have calcY : (∑ i,z i) = (∑ i,y i)+(∑ i,(x i-y i)) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro i _; dsimp [z]; omega
  constructor
  · rintro ⟨L,M,la,mb,eq⟩; let t := applyScript y M
    have xl := (reach x t).1.mp ⟨L,eq⟩; have yl := (reach y t).1.mp ⟨M,rfl⟩
    have ge : (∑ i,z i) ≤ ∑ i,t i := sum_le_sum fun i _ ↦ max_le (xl i) (yl i)
    have u := (reach x t).2 L eq; have v := (reach y t).2 M rfl; omega
  · rintro ⟨la,mb⟩; obtain ⟨L,l⟩ := (reach x z).1.mpr fun i ↦ le_max_left ..
    obtain ⟨M,m⟩ := (reach y z).1.mpr fun i ↦ le_max_right ..
    have u := (reach x z).2 L l; have v := (reach y z).2 M m
    exact ⟨L,M,by omega,by omega,l.trans m.symm⟩

end MathlibExt.InformationTheory.SingleSymbolDuplicationCones
