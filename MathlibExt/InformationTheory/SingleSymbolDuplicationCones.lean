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

Motivation (not stated by the declarations below): a word with a fixed sequence of runs can be
recorded by the vector of its run lengths minus one, and duplicating a single symbol then adds one
at the run containing it. The declarations themselves concern only natural-number vectors indexed
by a finite type and unit increments of their coordinates.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SingleSymbolDuplicationCones
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Unit increment at a coordinate.** For a natural-number vector indexed by a finite type and
a chosen index $i$, the vector that adds one at coordinate $i$ and leaves every other
coordinate unchanged.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. The book models substitutions on
fixed-length words. The unit increment is defined here. -/
def bump (x : I → ℕ) (i j : I) := if j=i then x j+1 else x j

/-- **Apply a finite script of unit increments.** Starting from a natural-number vector, apply
the unit increment at each index of a list in order (a left fold of `bump`); the empty list
leaves the vector unchanged.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan defines Hamming decoding for
equal-length words. The script of increments is defined here. -/
def applyScript (x : I → ℕ) (L : List I) := L.foldl bump x

/-- **Exact reachability and script length.** For natural-number vectors $x$ and $z$ indexed by
a finite type, some script of unit increments takes $x$ to $z$ iff $x_i\le z_i$ for every
index $i$. Every script that takes $x$ to $z$ has length exactly $\sum_i z_i-\sum_i x_i$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. The source compares substitution
balls. This reachability criterion is derived here. -/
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

/-- **Separate budgets for a common result.** For natural-number vectors $x$ and $y$ indexed by a
finite type and budgets $a$ and $b$, there are scripts of unit increments of lengths at most $a$
from $x$ and at most $b$ from $y$ reaching the same vector iff $\sum_i (y_i-x_i)\le a$ and
$\sum_i (x_i-y_i)\le b$, with subtraction truncated at zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Proposition 5.5 treats common
received words under substitutions. The budget criterion is derived here. -/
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
