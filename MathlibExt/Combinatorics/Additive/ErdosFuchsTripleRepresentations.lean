/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import MathlibExt.Combinatorics.Additive.ErdosFuchsPairRepresentations

import Mathlib.Algebra.Group.Indicator
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Three-fold Erdős–Fuchs theorem

We use the cubic form of the bounded-error Erdős–Fuchs argument. The coefficient
of the cubed indicator series is the count of ordered triples with the given sum,
including when the underlying set contains zero.

The statement is sourced to T. F. Bloom, Erdős Problems, Problem #764
(https://www.erdosproblems.com/764), and to the UnsolvedMath record UM-30007022
(`EP-764`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0. The statement is equivalent to
Formal Conjectures' `ErdosProblems/764.lean`; no code is imported from it.
-/

namespace MathlibExt.NumberTheory.TripleRepresentationSumErdosProblem764Wanted

open Finset
open AdditiveCombinatorics (orderedRepresentationCount)

open Classical in
/-- `1_A ∗ 1_A ∗ 1_A (n)`: the number of ordered triples of elements of `A` with sum `n`. -/
@[expose] public noncomputable def tripleRepresentations (A : Set ℕ) (n : ℕ) : ℕ :=
  ((Finset.Nat.antidiagonalTuple 3 n).filter fun x => ∀ i, x i ∈ A).card

/-- Erdős Problem 764: some `A ⊆ ℕ` and `c > 0` satisfy
`∑_{n ≤ N} 1_A ∗ 1_A ∗ 1_A (n) = c N + O(1)`. -/
@[expose] public def tripleRepresentationSumLinear : Prop :=
  ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧ ∃ C : ℝ, ∀ N : ℕ,
    |(∑ n ∈ Finset.range (N + 1), (tripleRepresentations A n : ℝ)) - c * N| ≤ C

private lemma card_two_tuple_filter (A : Set ℕ) (n : ℕ) :
    open Classical in
    ((Finset.Nat.antidiagonalTuple 2 n).filter fun x => ∀ i, x i ∈ A).card =
      orderedRepresentationCount A n := by
  classical
  rw [Finset.Nat.antidiagonalTuple_two, filter_map, card_map, orderedRepresentationCount]
  congr 1
  ext q
  simp only [mem_filter, Function.comp_apply, and_congr_right_iff]
  intro _
  change (∀ i : Fin 2, (![q.1, q.2] : Fin 2 → ℕ) i ∈ A) ↔ _
  simp [Fin.forall_fin_succ]

private lemma triple_count_eq_sum (A : Set ℕ) (n : ℕ) :
    open Classical in
    tripleRepresentations A n =
      ∑ p ∈ antidiagonal n, if p.1 ∈ A then orderedRepresentationCount A p.2 else 0 := by
  classical
  let s := (antidiagonal n).filter fun p => p.1 ∈ A
  let t := fun p : ℕ × ℕ => (Finset.Nat.antidiagonalTuple 2 p.2).filter fun x => ∀ i, x i ∈ A
  have hCard : tripleRepresentations A n = (s.sigma t).card := by
    unfold tripleRepresentations
    refine card_bij'
      (fun x _ => ⟨(x 0, ∑ i : Fin 2, Fin.tail x i), Fin.tail x⟩)
      (fun y _ => Fin.cons y.1.1 y.2) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hs, hA⟩ := mem_filter.mp hx
      have hsum : x 0 + ∑ i : Fin 2, Fin.tail x i = n := by
        rw [← Fin.sum_cons, Fin.cons_self_tail]
        exact Finset.Nat.mem_antidiagonalTuple.mp hs
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_antidiagonal.mpr hsum, hA 0⟩,
        mem_filter.mpr ⟨Finset.Nat.mem_antidiagonalTuple.mpr rfl, fun i => hA i.succ⟩⟩
    · intro y hy
      obtain ⟨hs, ht⟩ := mem_sigma.mp hy
      obtain ⟨hpair, ha⟩ := mem_filter.mp hs
      obtain ⟨htail, hb⟩ := mem_filter.mp ht
      refine mem_filter.mpr ⟨Finset.Nat.mem_antidiagonalTuple.mpr ?_, ?_⟩
      · rw [Fin.sum_cons, Finset.Nat.mem_antidiagonalTuple.mp htail]
        exact mem_antidiagonal.mp hpair
      · simpa only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ] using And.intro ha hb
    · intro x _
      exact Fin.cons_self_tail x
    · rintro ⟨⟨i, j⟩, x⟩ hy
      have hx := Finset.Nat.mem_antidiagonalTuple.mp (mem_filter.mp (mem_sigma.mp hy).2).1
      simp only [Fin.cons_zero, Fin.tail_cons, hx]
  rw [hCard, card_sigma]
  simp only [t, card_two_tuple_filter]
  exact sum_filter (s := antidiagonal n) (fun p => p.1 ∈ A)
    (fun p => orderedRepresentationCount A p.2)

private noncomputable def term (A : Set ℕ) (z : ℂ) (n : ℕ) : ℂ :=
  A.indicator (1 : ℕ → ℂ) n * z ^ n

private lemma pair_coeff (A : Set ℕ) (z : ℂ) (n : ℕ) :
    (∑ p ∈ antidiagonal n, term A z p.1 * term A z p.2) =
      (orderedRepresentationCount A n : ℂ) * z ^ n := by
  classical
  rw [orderedRepresentationCount, card_filter, Nat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [← mem_antidiagonal.mp hp, pow_add]
  by_cases ha : p.1 ∈ A <;> by_cases hb : p.2 ∈ A <;> simp [term, ha, hb]

private lemma tsum_indicator_cube (A : Set ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
    (∑' n, A.indicator (1 : ℕ → ℂ) n * z ^ n) ^ 3 =
      ∑' n, (tripleRepresentations A n : ℂ) * z ^ n := by
  classical
  let a := term A z
  let b := fun n => ∑ p ∈ antidiagonal n, a p.1 * a p.2
  have ha : Summable (fun n => ‖a n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (norm_nonneg _) hz)
    by_cases h : n ∈ A
    · simp [a, term, h, norm_pow]
    · simp [a, term, h, pow_nonneg]
  have hb : Summable (fun n => ‖b n‖) :=
    summable_norm_sum_mul_antidiagonal_of_summable_norm ha ha
  have hSquare : (∑' n, a n) ^ 2 = ∑' n, b n := by
    rw [pow_two]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha ha
  change (∑' n, a n) ^ 3 = _
  calc
    _ = (∑' n, a n) * (∑' n, b n) := by rw [← hSquare]; ring
    _ = ∑' n, ∑ p ∈ antidiagonal n, a p.1 * b p.2 :=
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha hb
    _ = _ := by
      apply tsum_congr
      intro n
      rw [triple_count_eq_sum, Nat.cast_sum, sum_mul]
      apply sum_congr rfl
      intro p hp
      simp only [a, b, pair_coeff]
      rw [← mem_antidiagonal.mp hp, pow_add]
      by_cases h : p.1 ∈ A
      · simp [term, h]; ring
      · simp [term, h]

/-- **Three-fold Erdős–Fuchs theorem.**

It is not the case that there are a set $A$ of natural numbers and reals $c > 0$ and $C$ with
$\bigl|\sum_{n=0}^{N} r_3(n) - cN\bigr| \le C$ for every $N$, where $r_3(n)$ is the number of
ordered triples of elements of $A$ with sum $n$.

This refutes [Erdős Problem 764 (three-fold Erdős–Fuchs
question)](triple-representation-sum-linear.md), the statement recorded as a proposition; per Erdős
Problems #764 (as read on 28 November 2026), the answer is no, proved in a strong form by Vaughan
(1972), who showed that $\sum_{n \le N} r_3(n) = cN + o\bigl(N^{1/4}/(\log N)^{1/2}\bigr)$ is
impossible.

Source: T. F. Bloom, Erdős Problems, Problem #764, https://www.erdosproblems.com/764.

Source: R. C. Vaughan, On the addition of sequences of integers, J. Number Theory 4 (1972), 1–16. -/
public theorem tripleRepresentationSumLinear_refuted : ¬ tripleRepresentationSumLinear := by
  rintro ⟨A, c, hc, C, h⟩
  exact _root_.AdditiveCombinatorics.ErdosFuchs.bounded_cube_prefix_error_impossible
    A (tripleRepresentations A) hc h (tsum_indicator_cube A)

end MathlibExt.NumberTheory.TripleRepresentationSumErdosProblem764Wanted
