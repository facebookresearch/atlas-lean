/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Infinitely many square products of fixed-size blocks

The following definitions describe the interval collections and finiteness assertions:

* [`MathlibExt.NumberTheory.SquareProductDisjointIntervalsErdosProblem363Wanted.IsSquareIntervalCollection`](https://www.erdosproblems.com/363)
* [`MathlibExt.NumberTheory.SquareProductDisjointIntervalsErdosProblem363Wanted.finitelyManySquareIntervalProducts`](https://www.erdosproblems.com/363)
* [`MathlibExt.NumberTheory.SquareProductDisjointIntervalsErdosProblem363Wanted.finitelyManySquareIntervalProductsOfSizes`](https://www.erdosproblems.com/363)

An elementary four-by-four grid supplies an injective family of eight disjoint blocks of four
positive integers, with square product.

## Main results

* [`MathlibExt.NumberTheory.SquareProductDisjointIntervalsErdosProblem363Wanted.finitelyManySquareIntervalProductsOfSizes_refuted`](https://www.erdosproblems.com/363):
  the fixed-size finiteness assertion is false.

Source: T. F. Bloom, Erdős Problems, Problem #363, https://www.erdosproblems.com/363.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SquareProductDisjointIntervalsErdosProblem363Wanted

/-- `S` is a list of pairwise disjoint intervals `[a, b]` of positive integers whose sizes are the
entries of `ks` and whose elements multiply to a perfect square. -/
def IsSquareIntervalCollection (ks : List ℕ) (S : List (Finset ℕ)) : Prop :=
  (∀ I ∈ S, ∃ a b : ℕ, 0 < a ∧ I = Finset.Icc a b) ∧ S.Pairwise Disjoint ∧
    S.map Finset.card = ks ∧ IsSquare (S.map fun I => ∏ m ∈ I, m).prod

/-- Erdős Problem 363: for every number `n` of intervals, only finitely many collections of `n`
pairwise disjoint intervals of positive integers, each with at least `4` elements, have a square
product. The sizes of the intervals are not fixed. -/
def finitelyManySquareIntervalProducts : Prop :=
  ∀ n : ℕ, {S : List (Finset ℕ) | S.length = n ∧ (∀ I ∈ S, 4 ≤ I.card) ∧
    IsSquareIntervalCollection (S.map Finset.card) S}.Finite

/-- Erdős Problem 363 with the sizes fixed as well, as in formal-conjectures: for all sizes
`k₁, …, kₙ ≥ 4`, only finitely many collections of disjoint intervals of positive integers of these
sizes have a square product. `finitelyManySquareIntervalProducts` implies it. -/
def finitelyManySquareIntervalProductsOfSizes : Prop :=
  ∀ ks : List ℕ, (∀ k ∈ ks, 4 ≤ k) →
    {S : List (Finset ℕ) | IsSquareIntervalCollection ks S}.Finite

private def block (a : ℕ) : Finset ℕ := Finset.Icc a (a + 3)

private def blocks (n : ℕ) : List (Finset ℕ) :=
  [block (10072 + 10080 * n),
    block (13432 + 13440 * n),
    block (20152 + 20160 * n),
    block (40312 + 40320 * n),
    block (5036 + 5040 * n),
    block (5756 + 5760 * n),
    block (6716 + 6720 * n),
    block (8060 + 8064 * n)]

private theorem block_prod (a : ℕ) :
    (∏ m ∈ block a, m) = a * (a + 1) * (a + 2) * (a + 3) := by
  unfold block
  rw [show a + 3 = (a + 2) + 1 by omega, Finset.prod_Icc_succ_top (by omega),
    show a + 2 = (a + 1) + 1 by omega, Finset.prod_Icc_succ_top (by omega),
    Finset.prod_Icc_succ_top (by omega), Finset.Icc_self, Finset.prod_singleton]

private theorem grid_square (f : Fin 4 → Fin 4 → ℕ) :
    IsSquare ((∏ i : Fin 4, ∏ j : Fin 4, (8 - (j : ℕ)) * f i j) *
      (∏ j : Fin 4, ∏ i : Fin 4, (4 - (i : ℕ)) * f i j)) := by
  have ht : (∏ j : Fin 4, ∏ i : Fin 4, f i j) = ∏ i, ∏ j, f i j :=
    Finset.prod_comm
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [ht]
  let c : ℕ := ∏ j : Fin 4, (8 - (j : ℕ))
  let r : ℕ := ∏ i : Fin 4, (4 - (i : ℕ))
  let g : ℕ := ∏ i : Fin 4, ∏ j : Fin 4, f i j
  change IsSquare ((c ^ 4 * g) * (r ^ 4 * g))
  refine ⟨c ^ 2 * r ^ 2 * g, ?_⟩
  ring

private theorem blocks_square (n : ℕ) :
    IsSquare (blocks n |>.map (fun I => ∏ m ∈ I, m) |>.prod) := by
  have h := grid_square
    ![![(1259 + 1260 * n), (1439 + 1440 * n), (1679 + 1680 * n), (2015 + 2016 * n)],
      ![(1679 + 1680 * n), (1919 + 1920 * n), (2239 + 2240 * n), (2687 + 2688 * n)],
      ![(2519 + 2520 * n), (2879 + 2880 * n), (3359 + 3360 * n), (4031 + 4032 * n)],
      ![(5039 + 5040 * n), (5759 + 5760 * n), (6719 + 6720 * n), (8063 + 8064 * n)]]
  simp only [Fin.prod_univ_four] at h
  dsimp at h
  simp only [blocks, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, block_prod]
  convert h using 1
  calc
    _ = ((8 * (1259 + 1260 * n)) * (7 * (1439 + 1440 * n)) *
          (6 * (1679 + 1680 * n)) * (5 * (2015 + 2016 * n))) *
        (((8 * (1679 + 1680 * n)) * (7 * (1919 + 1920 * n)) *
          (6 * (2239 + 2240 * n)) * (5 * (2687 + 2688 * n))) *
        (((8 * (2519 + 2520 * n)) * (7 * (2879 + 2880 * n)) *
          (6 * (3359 + 3360 * n)) * (5 * (4031 + 4032 * n))) *
        (((8 * (5039 + 5040 * n)) * (7 * (5759 + 5760 * n)) *
          (6 * (6719 + 6720 * n)) * (5 * (8063 + 8064 * n))) *
        (((4 * (1259 + 1260 * n)) * (3 * (1679 + 1680 * n)) *
          (2 * (2519 + 2520 * n)) * (1 * (5039 + 5040 * n))) *
        (((4 * (1439 + 1440 * n)) * (3 * (1919 + 1920 * n)) *
          (2 * (2879 + 2880 * n)) * (1 * (5759 + 5760 * n))) *
        (((4 * (1679 + 1680 * n)) * (3 * (2239 + 2240 * n)) *
          (2 * (3359 + 3360 * n)) * (1 * (6719 + 6720 * n))) *
        (((4 * (2015 + 2016 * n)) * (3 * (2687 + 2688 * n)) *
          (2 * (4031 + 4032 * n)) * (1 * (8063 + 8064 * n))) *
        (1)))))))) := by congr 12 <;> ring
    _ = _ := by simp [mul_assoc]

private theorem block_disjoint (a b : ℕ) (h : a + 3 < b) :
    Disjoint (block a) (block b) := by
  apply Finset.disjoint_left.mpr
  intro m hm hn
  simp only [block, Finset.mem_Icc] at hm hn
  omega

private theorem blocks_valid (n : ℕ) :
    IsSquareIntervalCollection [4, 4, 4, 4, 4, 4, 4, 4] (blocks n) := by
  refine ⟨?_, ?_, ?_, blocks_square n⟩
  · intro I hI
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine ⟨_, _, ?_, rfl⟩
      omega
  · simp only [blocks, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, forall_eq_or_imp, List.Pairwise.nil, false_implies, forall_const,
      and_true]
    repeat' apply And.intro
    all_goals
      first
      | apply block_disjoint; omega
      | apply Disjoint.symm; apply block_disjoint; omega
  · simp [blocks, block, Nat.card_Icc, Nat.add_assoc]
    omega

private theorem blocks_injective : Function.Injective blocks := by
  intro n m h
  have hb : block (10072 + 10080 * n) = block (10072 + 10080 * m) :=
    (List.cons.inj h).1
  have hn : 10072 + 10080 * n ∈ block (10072 + 10080 * m) := by
    rw [← hb]
    simp [block]
  have hm : 10072 + 10080 * m ∈ block (10072 + 10080 * n) := by
    rw [hb]
    simp [block]
  simp only [block, Finset.mem_Icc] at hn hm
  omega

/--
**Infinitely many square products of blocks of fixed sizes.**

It is not the case that for all sizes $k_1, \dots, k_n \ge 4$, only finitely many lists of pairwise
disjoint intervals $I_1, \dots, I_n$ of positive integers with $|I_i| = k_i$ have
$\prod_i \prod_{m \in I_i} m$ a perfect square. This refutes [Erdős Problem 363 with fixed block
sizes](finitely-many-square-interval-products-o.md), the statement recorded as a proposition. The
Erdős Problems page for Problem 363 states "This is false: Ulas [Ul05] has proved there are
infinitely many solutions when $n=4$ or $n\geq 6$ and $\lvert I_i\rvert=4$ for $1\leq i\leq n$", and
records that Bauer and Bennett proved the same for $n=3$ and $n=5$ with blocks of size $4$, and that
Bennett and Van Luijk found infinitely many solutions for $n\geq 5$ with blocks of size $5$ (page
read 10 December 2026, in a stored copy of 28 November 2026).

Source: T. F. Bloom, Erdős Problems, Problem #363, https://www.erdosproblems.com/363 (read 10
December 2026, in a stored copy of 28 November 2026); M. Ulas, On products of disjoint blocks of
consecutive integers, Enseign. Math. (2) (2005), 331–334; M. Bauer and M. A. Bennett, On a question
of Erdős and Graham, Enseign. Math. (2) (2007), 259–264.
-/
public theorem finitelyManySquareIntervalProductsOfSizes_refuted :
    ¬ finitelyManySquareIntervalProductsOfSizes := by
  intro h
  have hf := h [4, 4, 4, 4, 4, 4, 4, 4] (by simp)
  apply Set.infinite_range_of_injective blocks_injective
  exact hf.subset (by rintro _ ⟨n, rfl⟩; exact blocks_valid n)

end MathlibExt.NumberTheory.SquareProductDisjointIntervalsErdosProblem363Wanted
