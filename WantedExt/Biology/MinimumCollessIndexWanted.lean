/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import MathlibExt.Combinatorics.Enumerative.CollessIndex

/-!
# Minimum Colless index

The least Colless index $c_n$ of a rooted bifurcating tree with $n$ leaves satisfies a recurrence
over the two pending subtrees of the root, is attained by the maximally balanced tree, and has
closed forms through the binary expansion of $n$ and through the Takagi function. The minimum is
taken over `RootedBinaryTree (Finset.range n)`, the rooted binary trees on the leaves
$0, \dots, n - 1$: the Colless index does not depend on the leaf labels
(`RootedBinaryTree.collessIndex_relabel`), so this is the minimum over tree shapes.
-/

@[expose] public section

namespace WantedExt.Biology.MinimumCollessIndexWanted

open MathlibExt.Biology.Phylogenetics.TreeCount

/-- The **maximally balanced tree** with leaves labeled $a, a + 1, \dots, a + m - 1$: a single
leaf when $m \le 1$, and otherwise the join of the maximally balanced trees on the first
$\lceil m / 2 \rceil$ and on the last $\lfloor m / 2 \rfloor$ of these labels. Each internal
vertex thus splits its descendant leaves into parts whose sizes differ by at most one.

Source: T. M. Coronado, M. Fischer, L. Herbst, F. Rosselló and K. Wicke, "On the minimum value
of the Colless index and the bifurcating trees that achieve it", Journal of Mathematical
Biology 80 (2020), 1993–2054, https://doi.org/10.1007/s00285-020-01488-9; in the manuscript,
arXiv:1907.05064v2, Section 2 (p. 6). -/
def maximallyBalanced (a m : ℕ) : PlaneTree ℕ :=
  if h : m ≤ 1 then .leaf a
  else .node (maximallyBalanced a ((m + 1) / 2)) (maximallyBalanced (a + (m + 1) / 2) (m / 2))
termination_by m
decreasing_by all_goals omega

/-- **Minimum Colless index** (Coronado, Fischer, Herbst, Rosselló and Wicke 2020). Let $c_n$ be
the least Colless index of a rooted bifurcating tree with $n$ leaves, the minimum over the trees
on the leaves $0, \dots, n - 1$, and let $k_n = \lceil \log_2 n \rceil$.
Here $n$ is a positive integer, and $m,p,\ell$ and all exponents $m_j$ in the binary expansion are
nonnegative integers.

* *Recurrence.* $c_1 = 0$ and, for every $n \ge 2$, $c_n$ is the least value of
  $c_{n_a} + c_{n_b} + n_a - n_b$ over $n_a \ge n_b \ge 1$ with $n_a + n_b = n$, and equals
  $c_{\lceil n/2 \rceil} + c_{\lfloor n/2 \rfloor} + \lceil n/2 \rceil - \lfloor n/2 \rfloor$;
  equivalently, $c_{2n} = 2 c_n$ and $c_{2n+1} = c_{n+1} + c_n + 1$ for every $n \ge 1$.
* *Maximally balanced tree.* For $n \ge 1$, the maximally balanced tree on the leaves
  $0, \dots, n - 1$ has Colless index $c_n$.
* *Binary closed form.* If $n = \sum_{j=1}^{\ell} 2^{m_j}$ with $\ell \ge 1$ and
  $m_1 > \dots > m_\ell$, then $c_n = \sum_{j=2}^{\ell} 2^{m_j} (m_1 - m_j - 2(j - 2))$.
* *Takagi-curve form.* With $s(x)$ the distance from $x$ to the nearest integer and
  $\mathcal{T}(x) = \sum_{i \ge 0} 2^{-i} s(2^i x)$ the Takagi function, for every $n \ge 1$,
  $c_n = \sum_{j=1}^{k_n - 1} 2^j s(2^{-j} n) = 2^{k_n - 1}\, \mathcal{T}(n / 2^{k_n - 1} - 1)$.
* *Properties.* For every $m \ge 0$, $c_{2^m + 1} = m$; for every $n \ge 1$,
  $c_n < 2^{k_n} / 3$ and $c_n < n / 2$; for $m \ge 1$ and $1 \le p \le 2^m - 1$,
  $c_{2^m + p} = c_{2^{m+1} - p}$.
* *Automorphisms.* For every $n \ge 1$, $c_n = n - 1 - \log_2 A$, where $A$ is the number of
  automorphisms of the maximally balanced tree with $n$ leaves, counted as the permutations of
  its leaves that map it to itself up to exchanging children.

Source: T. M. Coronado, M. Fischer, L. Herbst, F. Rosselló and K. Wicke, "On the minimum value
of the Colless index and the bifurcating trees that achieve it", Journal of Mathematical
Biology 80 (2020), 1993–2054, https://doi.org/10.1007/s00285-020-01488-9; in the manuscript,
arXiv:1907.05064v2: Lemma 2 (p. 8), Theorem 1 and Corollary 2 (p. 11), Corollary 3 and
Theorem 2 (p. 12), Theorem 3 (p. 15) and Corollaries 4 and 5 (p. 17). -/
public theorem_wanted minimum_collessIndex (c : ℕ → ℕ)
    (hc : ∀ n, c n = sInf (Set.range (RootedBinaryTree.collessIndex (X := Finset.range n)))) :
    c 1 = 0 ∧
    (∀ n, 2 ≤ n →
      IsLeast {x | ∃ na nb, nb ≤ na ∧ 1 ≤ nb ∧ na + nb = n ∧ x = c na + c nb + (na - nb)}
        (c n) ∧
      c n = c ((n + 1) / 2) + c (n / 2) + ((n + 1) / 2 - n / 2)) ∧
    (∀ n, 1 ≤ n → c (2 * n) = 2 * c n ∧ c (2 * n + 1) = c (n + 1) + c n + 1) ∧
    (∀ n, 1 ≤ n → (maximallyBalanced 0 n).leaves = (Finset.range n).val ∧
      (maximallyBalanced 0 n).collessIndex = c n) ∧
    (∀ (n ℓ : ℕ) (m : ℕ → ℕ), 1 ≤ ℓ → (∀ i j, 1 ≤ i → i < j → j ≤ ℓ → m j < m i) →
      n = ∑ j ∈ Finset.Icc 1 ℓ, 2 ^ m j →
      (c n : ℤ) = ∑ j ∈ Finset.Icc 2 ℓ, 2 ^ m j * ((m 1 : ℤ) - m j - 2 * ((j : ℤ) - 2))) ∧
    (∀ n, 1 ≤ n →
      (c n : ℝ) = ∑ j ∈ Finset.Icc 1 (Nat.clog 2 n - 1),
        (2 : ℝ) ^ j * |(n : ℝ) / 2 ^ j - round ((n : ℝ) / 2 ^ j)| ∧
      (c n : ℝ) = (2 : ℝ) ^ ((Nat.clog 2 n : ℤ) - 1) *
        ∑' i : ℕ, (2 : ℝ)⁻¹ ^ i *
          |2 ^ i * ((n : ℝ) / 2 ^ ((Nat.clog 2 n : ℤ) - 1) - 1) -
            round (2 ^ i * ((n : ℝ) / 2 ^ ((Nat.clog 2 n : ℤ) - 1) - 1))|) ∧
    (∀ m, c (2 ^ m + 1) = m) ∧
    (∀ n, 1 ≤ n → (c n : ℝ) < (2 : ℝ) ^ Nat.clog 2 n / 3) ∧
    (∀ n, 1 ≤ n → (c n : ℝ) < n / 2) ∧
    (∀ m p, 1 ≤ m → 1 ≤ p → p ≤ 2 ^ m - 1 → c (2 ^ m + p) = c (2 ^ (m + 1) - p)) ∧
    (∀ n, 1 ≤ n → (c n : ℝ) = n - 1 - Real.logb 2 (Nat.card {σ : Equiv.Perm ℕ //
      (∀ k, n ≤ k → σ k = k) ∧
      Relation.EqvGen PlaneTree.Swap ((maximallyBalanced 0 n).relabel σ)
        (maximallyBalanced 0 n)}))

/-! ### Examples -/

-- The maximally balanced tree on three leaves joins a cherry and a leaf.
example : maximallyBalanced 0 3 = .node (.node (.leaf 0) (.leaf 1)) (.leaf 2) := by
  simp [maximallyBalanced]

-- The maximally balanced tree on five leaves has the leaves `0, …, 4` and Colless index
-- `2 = c₅`.
example : (maximallyBalanced 0 5).leaves = (Finset.range 5).val ∧
    (maximallyBalanced 0 5).collessIndex = 2 := by
  have h : maximallyBalanced 0 5 =
      .node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2)) (.node (.leaf 3) (.leaf 4)) := by
    simp [maximallyBalanced]
  rw [h]
  decide

-- The maximally balanced tree on six leaves joins two trees on three leaves: Colless index
-- `2 = c₆`.
example : (maximallyBalanced 0 6).collessIndex = 2 := by
  have h : maximallyBalanced 0 6 = .node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2))
      (.node (.node (.leaf 3) (.leaf 4)) (.leaf 5)) := by
    simp [maximallyBalanced]
  rw [h]
  decide

-- On eight leaves the maximally balanced tree is fully balanced: Colless index `0 = c₈`.
example : (maximallyBalanced 0 8).collessIndex = 0 := by
  have h : maximallyBalanced 0 8 =
      .node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3)))
        (.node (.node (.leaf 4) (.leaf 5)) (.node (.leaf 6) (.leaf 7))) := by
    simp [maximallyBalanced]
  rw [h]
  decide

-- The minimum Colless index of the statement is a function of the leaf count.
example : ∃ c : ℕ → ℕ,
    ∀ n, c n = sInf (Set.range (RootedBinaryTree.collessIndex (X := Finset.range n))) :=
  ⟨_, fun _ => rfl⟩

end WantedExt.Biology.MinimumCollessIndexWanted
