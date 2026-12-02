/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Interval.Set.Basic
import CSLibExt.Algorithms.Lean.DynamicProgramming.OptimalBST.Correctness
import all CSLibExt.Algorithms.Lean.DynamicProgramming.OptimalBST.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The quadrangle inequality and the interval recurrence

Sources: F. F. Yao, "Efficient Dynamic Programming Using Quadrangle Inequalities", Proceedings
of the 12th ACM Symposium on Theory of Computing (STOC), 1980 (Section 2 and Example 2 of its
technical report version, Xerox PARC CSL-80-4, 1980); D. E. Knuth, "Optimum Binary Search Trees",
Acta Informatica 1 (1971).

A function on the intervals `0 ≤ i ≤ j ≤ n` is a function `f : ℕ → ℕ → R` of which only the
values `f i j` with `i ≤ j ≤ n` are used.

* `QuadrangleInequality n f`: `f i j + f i' j' ≤ f i j' + f i' j` whenever
  `i ≤ i' ≤ j ≤ j' ≤ n`.
* `MonotoneOnIntervals n f`: `f i' j ≤ f i j'` whenever `i ≤ i' ≤ j ≤ j' ≤ n`, that is, whenever
  the interval `[i', j]` lies in the interval `[i, j']` (`monotoneOnIntervals_iff_subset`).
* `intervalCost w`: the interval recurrence `c(i, i) = 0`,
  `c(i, j) = w(i, j) + min_{i < k ≤ j} (c(i, k - 1) + c(k, j))` for `i < j`.
* `largestOptimalRoot w i j h`: for `i < j`, the largest `k` with `i < k ≤ j` minimizing
  `c(i, k - 1) + c(k, j)`.
* `knuthWeight p q`: Knuth's weight `w(i, j) = ∑_{i < k ≤ j} p k + ∑_{i ≤ g ≤ j} q g`.
* `weightedSearchCost p q tree`: Knuth's weighted search cost of a binary search tree on the keys
  `1, …, n`, which charges `depth + 1` for the key `k` (weight `p k`) and `depth` for the `g`-th
  empty subtree from the left (weight `q g`).

`intervalCost_knuthWeight_minimal` states that, for Knuth's weight, `c(0, n)` is the least
weighted search cost of a binary search tree on the keys `1, …, n`. Its proof shows that the
table of the optimal binary search tree procedure
(`Cslib.Algorithms.Lean.OptimalBST.optimalBST_table_spec`) holds `c(a, b) + ∑_{a ≤ g ≤ b} q g`,
whose value at `(0, n)` is the least expected search cost
(`Cslib.Algorithms.Lean.OptimalBST.optimalBST_minimal`); that cost charges `depth + 1` for each
empty subtree, so it exceeds Knuth's weighted search cost by the total gap weight.
-/

set_option autoImplicit false

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.BinarySearchTree
open scoped BigOperators

namespace Cslib.Algorithms.Lean.KnuthYao

universe u

variable {R : Type u}

/-! ### Conditions on functions on intervals -/

/-- **The quadrangle inequality.** Let $R$ be a type with an addition and a relation $\le$, and
let $n$ be a natural number. A function $f$ on the intervals $0 \le i \le j \le n$, given as a
function $f : \mathbb{N} \to \mathbb{N} \to R$ of which only the values $f(i, j)$ with
$i \le j \le n$ are used, satisfies the quadrangle inequality if
$$f(i, j) + f(i', j') \le f(i, j') + f(i', j)$$
whenever $i \le i' \le j \le j' \le n$.
Source: F. F. Yao, "Efficient Dynamic Programming Using Quadrangle Inequalities", STOC 1980. -/
@[expose] public def QuadrangleInequality [Add R] [LE R] (n : ℕ) (f : ℕ → ℕ → R) : Prop :=
  ∀ ⦃i i' j j' : ℕ⦄, i ≤ i' → i' ≤ j → j ≤ j' → j' ≤ n →
    f i j + f i' j' ≤ f i j' + f i' j

/-- **Monotonicity on intervals.** Let $R$ be a type with a relation $\le$, and let $n$ be a
natural number. A function $f$ on the intervals $0 \le i \le j \le n$, given as a function
$f : \mathbb{N} \to \mathbb{N} \to R$ of which only the values $f(i, j)$ with $i \le j \le n$ are
used, is monotone on intervals if $f(i', j) \le f(i, j')$ whenever $[i', j] \subseteq [i, j']$ for
intervals $[i', j]$ and $[i, j']$ of $[0, n]$, that is, whenever $i \le i' \le j \le j' \le n$.
Source: F. F. Yao, "Efficient Dynamic Programming Using Quadrangle Inequalities", STOC 1980. -/
@[expose] public def MonotoneOnIntervals [LE R] (n : ℕ) (f : ℕ → ℕ → R) : Prop :=
  ∀ ⦃i i' j j' : ℕ⦄, i ≤ i' → i' ≤ j → j ≤ j' → j' ≤ n → f i' j ≤ f i j'

-- Monotonicity on intervals, stated with the inclusion `[i', j] ⊆ [i, j']` of an interval
-- `[i', j]` (`i' ≤ j`) in an interval `[i, j']` with `j' ≤ n`.
public theorem monotoneOnIntervals_iff_subset [LE R] (n : ℕ) (f : ℕ → ℕ → R) :
    MonotoneOnIntervals n f ↔ ∀ ⦃i i' j j' : ℕ⦄, i' ≤ j → j' ≤ n →
      Set.Icc i' j ⊆ Set.Icc i j' → f i' j ≤ f i j' := by
  constructor
  · intro h i i' j j' hi'j hj' hsub
    have hi' := hsub (Set.left_mem_Icc.mpr hi'j)
    have hj := hsub (Set.right_mem_Icc.mpr hi'j)
    exact h hi'.1 hi'j hj.2 hj'
  · intro h i i' j j' hii' hi'j hjj' hj'
    exact h hi'j hj' (Set.Icc_subset_Icc hii' hjj')

/-! ### The interval recurrence -/

/-- **The interval recurrence.** Let $R$ be a linearly ordered type with an addition and a zero,
and let $w : \mathbb{N} \to \mathbb{N} \to R$. The interval recurrence with weight $w$ is the
function $c : \mathbb{N} \to \mathbb{N} \to R$ given by $c(i, j) = 0$ for $j \le i$, in
particular $c(i, i) = 0$, and
$$c(i, j) = w(i, j) + \min_{i < k \le j} \big(c(i, k - 1) + c(k, j)\big) \qquad (i < j).$$
Each value $c(i, j)$ depends only on the values $w(i', j')$ with $i \le i' \le j' \le j$.
Source: F. F. Yao, "Efficient Dynamic Programming Using Quadrangle Inequalities", STOC 1980. -/
public def intervalCost [Add R] [Zero R] [LinearOrder R] (w : ℕ → ℕ → R) (i j : ℕ) : R :=
  if h : i < j then
    w i j + (Finset.Ioc i j).attach.inf' (by simpa using h) fun k =>
      intervalCost w i (k.1 - 1) + intervalCost w k.1 j
  else 0
termination_by j - i
decreasing_by
  all_goals
    have := Finset.mem_Ioc.mp k.2
    omega

section Recurrence

variable [Add R] [Zero R] [LinearOrder R]

public theorem intervalCost_of_le (w : ℕ → ℕ → R) {i j : ℕ} (h : j ≤ i) :
    intervalCost w i j = 0 := by
  rw [intervalCost]
  simp [Nat.not_lt.mpr h]

@[simp] public theorem intervalCost_self (w : ℕ → ℕ → R) (i : ℕ) : intervalCost w i i = 0 :=
  intervalCost_of_le w le_rfl

public theorem intervalCost_of_lt (w : ℕ → ℕ → R) {i j : ℕ} (h : i < j) :
    intervalCost w i j = w i j + (Finset.Ioc i j).inf' (Finset.nonempty_Ioc.mpr h)
      (fun k => intervalCost w i (k - 1) + intervalCost w k j) := by
  rw [intervalCost]
  simp only [h, ↓reduceDIte]
  congr 1
  apply le_antisymm
  · exact Finset.le_inf' _ _ fun k hk => Finset.inf'_le _ (Finset.mem_attach _ ⟨k, hk⟩)
  · exact Finset.le_inf' _ _ fun k _ => Finset.inf'_le _ k.2

-- The value `intervalCost w i j` depends only on the values `w i' j'` with `i ≤ i' ≤ j' ≤ j`.
public theorem intervalCost_congr {w w' : ℕ → ℕ → R} {i j : ℕ}
    (h : ∀ i' j', i ≤ i' → i' ≤ j' → j' ≤ j → w i' j' = w' i' j') :
    intervalCost w i j = intervalCost w' i j := by
  induction hd : j - i using Nat.strong_induction_on generalizing i j with
  | _ d ih =>
    rcases lt_or_ge i j with hij | hji
    · rw [intervalCost_of_lt w hij, intervalCost_of_lt w' hij, h i j le_rfl hij.le le_rfl]
      congr 1
      refine Finset.inf'_congr _ rfl fun k hk => ?_
      have hk := Finset.mem_Ioc.mp hk
      rw [ih (k - 1 - i) (by omega) (fun i' j' h₁ h₂ h₃ => h i' j' h₁ h₂ (by omega)) rfl,
        ih (j - k) (by omega) (fun i' j' h₁ h₂ h₃ => h i' j' (by omega) h₂ h₃) rfl]
    · rw [intervalCost_of_le w hji, intervalCost_of_le w' hji]

end Recurrence

/-! ### The largest optimal root -/

/-- **The largest optimal root.** Let $R$ be a linearly ordered type with an addition and a zero,
let $w : \mathbb{N} \to \mathbb{N} \to R$, and let $c$ be the interval recurrence with weight $w$:
$c(i, i) = 0$ and $c(i, j) = w(i, j) + \min_{i < k \le j} \big(c(i, k - 1) + c(k, j)\big)$ for
$i < j$. For $i < j$, the largest optimal root $K(i, j)$ is the largest minimizing root: the
largest $k$ with $i < k \le j$ such that
$$c(i, k - 1) + c(k, j) \le c(i, k' - 1) + c(k', j)$$
for every $k'$ with $i < k' \le j$. It is defined only for $i < j$.
Source: F. F. Yao, "Efficient Dynamic Programming Using Quadrangle Inequalities", STOC 1980. -/
public def largestOptimalRoot [Add R] [Zero R] [LinearOrder R] (w : ℕ → ℕ → R) (i j : ℕ)
    (h : i < j) : ℕ :=
  ((Finset.Ioc i j).filter fun k => ∀ k' ∈ Finset.Ioc i j,
      intervalCost w i (k - 1) + intervalCost w k j ≤
        intervalCost w i (k' - 1) + intervalCost w k' j).max' (by
    obtain ⟨k, hk, hmin⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_Ioc.mpr h)
      (fun k' => intervalCost w i (k' - 1) + intervalCost w k' j)
    refine ⟨k, Finset.mem_filter.mpr ⟨hk, fun k' hk' => ?_⟩⟩
    rw [← hmin]
    exact Finset.inf'_le _ hk')

section Root

variable [Add R] [Zero R] [LinearOrder R]

private theorem largestOptimalRoot_mem_filter (w : ℕ → ℕ → R) {i j : ℕ} (h : i < j) :
    largestOptimalRoot w i j h ∈ (Finset.Ioc i j).filter fun k => ∀ k' ∈ Finset.Ioc i j,
      intervalCost w i (k - 1) + intervalCost w k j ≤
        intervalCost w i (k' - 1) + intervalCost w k' j :=
  Finset.max'_mem _ _

public theorem largestOptimalRoot_mem (w : ℕ → ℕ → R) {i j : ℕ} (h : i < j) :
    largestOptimalRoot w i j h ∈ Finset.Ioc i j :=
  (Finset.mem_filter.mp (largestOptimalRoot_mem_filter w h)).1

public theorem largestOptimalRoot_minimizes (w : ℕ → ℕ → R) {i j : ℕ} (h : i < j) {k : ℕ}
    (hk : k ∈ Finset.Ioc i j) :
    intervalCost w i (largestOptimalRoot w i j h - 1) +
        intervalCost w (largestOptimalRoot w i j h) j ≤
      intervalCost w i (k - 1) + intervalCost w k j :=
  (Finset.mem_filter.mp (largestOptimalRoot_mem_filter w h)).2 k hk

public theorem intervalCost_eq_largestOptimalRoot (w : ℕ → ℕ → R) {i j : ℕ} (h : i < j) :
    intervalCost w i j = w i j + (intervalCost w i (largestOptimalRoot w i j h - 1) +
      intervalCost w (largestOptimalRoot w i j h) j) := by
  rw [intervalCost_of_lt w h]
  congr 1
  exact le_antisymm (Finset.inf'_le _ (largestOptimalRoot_mem w h))
    (Finset.le_inf' _ _ fun k hk => largestOptimalRoot_minimizes w h hk)

public theorem le_largestOptimalRoot (w : ℕ → ℕ → R) {i j : ℕ} (h : i < j) {k : ℕ}
    (hk : k ∈ Finset.Ioc i j)
    (hmin : ∀ k' ∈ Finset.Ioc i j, intervalCost w i (k - 1) + intervalCost w k j ≤
      intervalCost w i (k' - 1) + intervalCost w k' j) :
    k ≤ largestOptimalRoot w i j h :=
  Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hk, hmin⟩)

end Root

/-! ### Knuth's weight and the weighted search cost -/

/-- **Knuth's weight.** Let $R$ be an additive commutative monoid and let
$p, q : \mathbb{N} \to R$, the key weights $p_k$ and the gap weights $q_g$. Knuth's weight is the
function on pairs of natural numbers
$$w(i, j) = \sum_{i < k \le j} p_k + \sum_{i \le g \le j} q_g,$$
both sums being empty, so $w(i, j) = 0$, when $j < i$.

Source: D. E. Knuth, "Optimum Binary Search Trees", Acta Informatica 1 (1971).

Source: F. F. Yao, "Efficient Dynamic Programming Using Quadrangle Inequalities", STOC 1980. -/
@[expose] public def knuthWeight [AddCommMonoid R] (p q : ℕ → R) (i j : ℕ) : R :=
  ∑ k ∈ Finset.Ioc i j, p k + ∑ g ∈ Finset.Icc i j, q g

-- The key part of Knuth's weighted search cost of a subtree whose root has depth `depth`:
-- `depth + 1` times `p (k + 1)` for each node labelled `k`.
@[expose] public def keySearchCost [AddCommMonoid R] {n : ℕ} (p : ℕ → R) :
    ℕ → BinaryTree (Fin n) → R
  | _, .nil => 0
  | depth, .node key left right =>
      (depth + 1) • p (key.val + 1) + keySearchCost p (depth + 1) left +
        keySearchCost p (depth + 1) right

-- The gap part of Knuth's weighted search cost of a subtree whose root has depth `depth` and
-- whose leftmost empty subtree is the `first`-th empty subtree, from the left, of the whole tree:
-- `depth` times `q g` for the `g`-th empty subtree.
@[expose] public def gapSearchCost [AddCommMonoid R] {α : Type*} (q : ℕ → R) :
    ℕ → ℕ → BinaryTree α → R
  | depth, first, .nil => depth • q first
  | depth, first, .node _ left right =>
      gapSearchCost q (depth + 1) first left +
        gapSearchCost q (depth + 1) (first + left.numLeaves) right

/-- **Weighted search cost of a binary search tree.** Let $R$ be an additive commutative monoid,
let $n$ be a natural number, and let $p, q : \mathbb{N} \to R$. Let $T$ be a binary tree whose
nodes are labelled by elements of $\{0, \dots, n - 1\}$, the node labelled $k$ standing for the
key $k + 1$. With the root at depth $0$, the weighted search cost of $T$ is
$$\sum_{v} (d_v + 1)\, p_{k_v + 1} + \sum_{g} \ell_g\, q_g,$$
where $v$ runs over the nodes of $T$, $k_v$ is the label of $v$ and $d_v$ its depth, $\ell_g$ is
the depth of the $g$-th empty subtree of $T$ from the left (counting from $0$), and $m\, x$ is
the $m$-fold sum of $x$ in $R$. When the inorder traversal of $T$ is $0, 1, \dots, n - 1$, so that
$T$ is a binary search tree on the keys $1, \dots, n$ with $n + 1$ empty subtrees, this is
$\sum_{k=1}^{n} (d_k + 1)\, p_k + \sum_{g=0}^{n} \ell_g\, q_g$, where $d_k$ is the depth of the
key $k$.

Source: D. E. Knuth, "Optimum Binary Search Trees", Acta Informatica 1 (1971).

Source: F. F. Yao, "Efficient Dynamic Programming Using Quadrangle Inequalities", STOC 1980. -/
@[expose] public def weightedSearchCost [AddCommMonoid R] {n : ℕ} (p q : ℕ → R)
    (tree : BinaryTree (Fin n)) : R :=
  keySearchCost p 0 tree + gapSearchCost q 0 0 tree

/-! ### Relation to the optimal binary search tree table -/

section Table

variable [AddCommMonoid R]

private def keyWeights (n : ℕ) (p : ℕ → R) : Vector R n :=
  Vector.ofFn fun k : Fin n => p (k.val + 1)

private def gapWeights (n : ℕ) (q : ℕ → R) : Vector R (n + 1) :=
  Vector.ofFn fun g : Fin (n + 1) => q g.val

private theorem sum_fin_ite_eq_sum_Ico {N : ℕ} (f : ℕ → R) {a b : ℕ} (hb : b ≤ N) :
    (∑ i : Fin N, if a ≤ i.val ∧ i.val < b then f i.val else 0) = ∑ i ∈ Finset.Ico a b, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if a ≤ i ∧ i < b then f i else 0), ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

private theorem tableWeight_eq_knuthWeight (n : ℕ) (p q : ℕ → R) {a b : ℕ} (hb : b ≤ n) :
    ((∑ i : Fin n, if a ≤ i.val ∧ i.val < b then (keyWeights n p)[i.val] else 0) +
        ∑ i : Fin (n + 1), if a ≤ i.val ∧ i.val ≤ b then (gapWeights n q)[i.val] else 0) =
      knuthWeight p q a b := by
  have hkeys := sum_fin_ite_eq_sum_Ico (N := n) (fun i => p (i + 1)) (a := a) hb
  have hgaps := sum_fin_ite_eq_sum_Ico (N := n + 1) q (a := a) (b := b + 1) (by omega)
  simp only [keyWeights, gapWeights, Vector.getElem_ofFn, Nat.lt_succ_iff] at hkeys hgaps ⊢
  have hIoc : Finset.Ico (a + 1) (b + 1) = Finset.Ioc a b := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have hIcc : Finset.Ico a (b + 1) = Finset.Icc a b := by
    ext g
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hkeys, hgaps, knuthWeight, Finset.sum_Ico_add' (f := p) (c := 1), hIoc, hIcc]

private theorem sum_Icc_split (q : ℕ → R) {a t b : ℕ} (hat : a ≤ t) (htb : t < b) :
    ∑ g ∈ Finset.Icc a t, q g + ∑ g ∈ Finset.Icc (t + 1) b, q g = ∑ g ∈ Finset.Icc a b, q g := by
  have hIcc : ∀ x y : ℕ, Finset.Icc x y = Finset.Ico x (y + 1) := fun x y => by
    ext g
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hIcc, hIcc, hIcc, Finset.sum_Ico_consecutive _ (by omega) (by omega)]

/-- Each entry `e[a][b]` (`a ≤ b ≤ n`) of the cost table of the optimal binary search tree
procedure, on the key weights `p 1, …, p n` and the gap weights `q 0, …, q n`, is
`intervalCost (knuthWeight p q) a b + ∑_{a ≤ g ≤ b} q g`. -/
private theorem table_eq_intervalCost [LinearOrder R] [IsOrderedAddMonoid R] (n : ℕ)
    (p q : ℕ → R) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    (OptimalBST.optimalBST (keyWeights n p) (gapWeights n q)).ret.1[a][b] =
      intervalCost (knuthWeight p q) a b + ∑ g ∈ Finset.Icc a b, q g := by
  obtain ⟨hdiag, hcell⟩ :=
    OptimalBST.optimalBST_table_spec n (keyWeights n p) (gapWeights n q)
  induction hd : b - a using Nat.strong_induction_on generalizing a b with
  | _ d ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have hq := hdiag ⟨a, by omega⟩
      dsimp only at hq
      rw [hq, intervalCost_self, zero_add, Finset.Icc_self, Finset.sum_singleton]
      simp [gapWeights]
    · obtain ⟨r, har, hrb, -, hrec, hmin⟩ := hcell ⟨a, by omega⟩ ⟨b, by omega⟩ hlt
      dsimp only at har hrb hrec hmin
      rw [tableWeight_eq_knuthWeight n p q hb] at hrec hmin
      -- Each candidate of the table is a candidate of the recurrence plus the gap weights.
      have hcand : ∀ t (_ : a ≤ t) (_ : t < b),
          (OptimalBST.optimalBST (keyWeights n p) (gapWeights n q)).ret.1[a][t] +
              (OptimalBST.optimalBST (keyWeights n p) (gapWeights n q)).ret.1[t + 1][b] +
              knuthWeight p q a b =
            (intervalCost (knuthWeight p q) a (t + 1 - 1) +
                intervalCost (knuthWeight p q) (t + 1) b) +
              knuthWeight p q a b + ∑ g ∈ Finset.Icc a b, q g := by
        intro t hat htb
        rw [ih (t - a) (by omega) hat (by omega) rfl, ih (b - (t + 1)) (by omega) (by omega) hb rfl,
          Nat.add_sub_cancel, ← sum_Icc_split q hat htb]
        ac_rfl
      obtain ⟨k, hk, hkmin⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_Ioc.mpr hlt)
        (fun k => intervalCost (knuthWeight p q) a (k - 1) + intervalCost (knuthWeight p q) k b)
      have hk' := Finset.mem_Ioc.mp hk
      rw [intervalCost_of_lt _ hlt]
      apply le_antisymm
      · have hle := (hmin ⟨k - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)).1
        dsimp only at hle
        rw [hcand (k - 1) (by omega) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ k)] at hle
        rw [hkmin]
        calc _ ≤ _ := hle
          _ = _ := by ac_rfl
      · rw [hrec, hcand r har hrb, Nat.add_sub_cancel]
        have hinf := Finset.inf'_le (fun k => intervalCost (knuthWeight p q) a (k - 1) +
          intervalCost (knuthWeight p q) k b) (Finset.mem_Ioc.mpr ⟨by omega, hrb⟩ :
            r.val + 1 ∈ Finset.Ioc a b)
        rw [Nat.add_sub_cancel] at hinf
        calc _ ≤ knuthWeight p q a b + (intervalCost (knuthWeight p q) a r +
                intervalCost (knuthWeight p q) (r + 1) b) + ∑ g ∈ Finset.Icc a b, q g :=
              add_le_add (add_le_add le_rfl hinf) le_rfl
          _ = _ := by ac_rfl

/-- The key part of the expected search cost of the optimal binary search tree module, on the
key weights `p 1, …, p n`, is `keySearchCost p`. -/
private theorem keyCost_keyWeights (n : ℕ) (p : ℕ → R) (tree : BinaryTree (Fin n))
    (depth : ℕ) : OptimalBST.keyCost (keyWeights n p) depth tree = keySearchCost p depth tree := by
  induction tree generalizing depth with
  | nil => rfl
  | node key left right ihLeft ihRight =>
    simp only [OptimalBST.keyCost, keySearchCost, ihLeft, ihRight]
    simp [keyWeights]

/-- `gapSearchCost q depth first tree` charges the `i`-th entry of the list of depths of the
empty subtrees of `tree` (from the left) times `q (first + i)`. -/
private theorem gapSearchCost_eq_sum {n : ℕ} (q : ℕ → R) (tree : BinaryTree (Fin n)) :
    ∀ depth first, gapSearchCost q depth first tree =
      ∑ i ∈ Finset.range (OptimalBST.dummyDepths tree depth).length,
        (OptimalBST.dummyDepths tree depth).getD i 0 • q (first + i) := by
  induction tree with
  | nil => intro depth first; simp [gapSearchCost, OptimalBST.dummyDepths]
  | node key left right ihLeft ihRight =>
    intro depth first
    simp only [gapSearchCost, OptimalBST.dummyDepths, List.length_append, Finset.sum_range_add,
      ihLeft, ihRight, OptimalBST.dummyDepths_length]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [OptimalBST.dummyDepths_length]; exact hi)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [OptimalBST.dummyDepths_length]; omega),
        OptimalBST.dummyDepths_length, Nat.add_sub_cancel_left, Nat.add_assoc]

/-- The expected search cost of the optimal binary search tree module, which charges
`depth + 1` for each gap, is Knuth's weighted search cost plus the total gap weight. -/
private theorem expectedSearchCost_eq (n : ℕ) (p q : ℕ → R) (tree : BinaryTree (Fin n))
    (h : inorder tree = List.finRange n) :
    OptimalBST.expectedSearchCost n (keyWeights n p) (gapWeights n q) tree h =
      weightedSearchCost p q tree + ∑ g ∈ Finset.range (n + 1), q g := by
  have hLength : (OptimalBST.dummyDepths tree 0).length = n + 1 := by
    rw [OptimalBST.dummyDepths_length, BinaryTree.numLeaves_eq_numNodes_succ,
      numNodes_eq_length_inorder, h]
    simp
  rw [OptimalBST.expectedSearchCost]
  change OptimalBST.keyCost (keyWeights n p) 0 tree +
      (∑ i : Fin (n + 1), ((OptimalBST.dummyDepths tree 0)[i.val]'(by omega) + 1) •
        (gapWeights n q)[i.val]) = _
  have hsum : (∑ i : Fin (n + 1), ((OptimalBST.dummyDepths tree 0)[i.val]'(by omega) + 1) •
        (gapWeights n q)[i.val]) =
      ∑ i ∈ Finset.range (n + 1), ((OptimalBST.dummyDepths tree 0).getD i 0 + 1) • q i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.val < (OptimalBST.dummyDepths tree 0).length := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, gapWeights]
  rw [hsum, keyCost_keyWeights, weightedSearchCost, gapSearchCost_eq_sum, hLength]
  simp only [add_nsmul, one_nsmul, Finset.sum_add_distrib, zero_add]
  ac_rfl

end Table

/-! ### The optimal binary search tree -/

/-- **Knuth's interval recurrence gives the least weighted search cost of a binary search
tree.** Let $R$ be a linearly ordered cancellative additive commutative monoid, let $n$ be a
natural number, and let $p, q : \mathbb{N} \to R$, of which only the key weights
$p_1, \dots, p_n$ and the gap weights $q_0, \dots, q_n$ are used. Let $c$ be the interval
recurrence with Knuth's weight $w(i, j) = \sum_{i < k \le j} p_k + \sum_{i \le g \le j} q_g$:
$c(i, i) = 0$ and $c(i, j) = w(i, j) + \min_{i < k \le j} \big(c(i, k - 1) + c(k, j)\big)$ for
$i < j$.
Consider the binary trees whose nodes are labelled by $0, \dots, n - 1$ and whose inorder
traversal is $0, 1, \dots, n - 1$: binary search trees on the keys $1, \dots, n$, the node
labelled $k - 1$ holding the key $k$. Such a tree has $n + 1$ empty subtrees. With the root at
depth $0$, the weighted search cost of such a tree is
$$\sum_{k=1}^{n} (d_k + 1)\, p_k + \sum_{g=0}^{n} \ell_g\, q_g,$$
where $d_k$ is the depth of the node holding the key $k$, $\ell_g$ is the depth of the $g$-th
empty subtree from the left (counting from $0$), and $m\, x$ is the $m$-fold sum of $x$ in $R$.
Then $c(0, n)$ is the least weighted search cost of such a tree: some such tree has weighted
search cost $c(0, n)$, and every such tree has weighted search cost at least $c(0, n)$.

Source: D. E. Knuth, "Optimum Binary Search Trees", Acta Informatica 1 (1971).

Source: F. F. Yao, "Efficient Dynamic Programming Using Quadrangle Inequalities", STOC 1980. -/
public theorem intervalCost_knuthWeight_minimal [AddCommMonoid R] [LinearOrder R]
    [IsOrderedCancelAddMonoid R] (n : ℕ) (p q : ℕ → R) :
    IsLeast {z : R | ∃ (tree : BinaryTree (Fin n)) (_ : inorder tree = List.finRange n),
      weightedSearchCost p q tree = z} (intervalCost (knuthWeight p q) 0 n) := by
  have hmin := OptimalBST.optimalBST_minimal n (keyWeights n p) (gapWeights n q)
  have htab := table_eq_intervalCost n p q (Nat.zero_le n) le_rfl
  have hQ : ∑ g ∈ Finset.Icc 0 n, q g = ∑ g ∈ Finset.range (n + 1), q g := by
    congr 1
    ext g
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  rw [hQ] at htab
  refine ⟨?_, ?_⟩
  · obtain ⟨tree, h, hcost⟩ := hmin.1
    refine ⟨tree, h, ?_⟩
    rw [expectedSearchCost_eq, htab] at hcost
    exact add_right_cancel hcost
  · rintro z ⟨tree, h, rfl⟩
    have hle := hmin.2 ⟨tree, h, rfl⟩
    rw [expectedSearchCost_eq, htab] at hle
    exact le_of_add_le_add_right hle

end Cslib.Algorithms.Lean.KnuthYao
