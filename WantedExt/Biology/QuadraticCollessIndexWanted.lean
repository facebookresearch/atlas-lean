/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import WantedExt.Biology.YuleSecondMomentWanted

/-!
# Extremal values and moments of the quadratic Colless index

The quadratic Colless index of a rooted binary tree sums the squares of the balance values of its
internal vertices. Bartoszek, Coronado, Mir and Rosselló show that, over the trees with $n$
leaves, it is least exactly at the maximally balanced trees and greatest exactly at the
caterpillars, and they compute its mean and variance under the uniform and Yule models. The trees
are taken on the leaves $1, \dots, n$, the label sets on which the Yule probabilities `yuleLaw` of
`WantedExt.Biology.YuleSecondMomentWanted` are defined; the uniform model gives each of these
trees the same weight.

## Implementation notes

* As in the source (Section 2, p. 4), a tree is maximally balanced when every internal vertex has
  balance value at most $1$, that is, splits its $k$ descendant leaves as $\lceil k/2 \rceil$
  and $\lfloor k/2 \rfloor$. The statement reads this, and being a caterpillar, on a drawing of
  the unordered tree: it asks for a drawing with the property.
* The source defines the comb $K_n$ as the tree whose internal vertices have pairwise different
  numbers of descendant leaves (Section 2, p. 4). `IsCaterpillar` uses the recursive
  description: one subtree of the root is a single leaf and the other is a caterpillar.
* The mean and the variance under the Yule model are taken with the weights `yuleLaw`; that these
  weights sum to $1$ is part of the wanted statement `yule_secondMoment_recursion`.

## References

* K. Bartoszek, T. M. Coronado, A. Mir and F. Rosselló, *Squaring within the Colless index yields
  a better balance index*, Mathematical Biosciences 331 (2021), 108503,
  https://doi.org/10.1016/j.mbs.2020.108503; not read for this pull request.
* T. M. Coronado, A. Mir and F. Rosselló, *Squaring within the Colless index yields a better
  balance index*, arXiv:2007.14731v1 (2020), https://doi.org/10.48550/arXiv.2007.14731: the
  version read, whose numbering the locators of this module follow.
-/

@[expose] public section

namespace WantedExt.Biology.QuadraticCollessIndexWanted

open MathlibExt.Biology.Phylogenetics.TreeCount WantedExt.Biology.YuleSecondMomentWanted
open scoped Nat

private theorem balanceValues_swap {α : Type*} {s t : PlaneTree α} (h : PlaneTree.Swap s t) :
    s.balanceValues = t.balanceValues := by
  induction h with
  | root l r => simp [PlaneTree.balanceValues, Nat.dist_comm, add_comm]
  | left r h ih => simp only [PlaneTree.balanceValues, swap_leaves h, ih]
  | right l h ih => simp only [PlaneTree.balanceValues, swap_leaves h, ih]

/-- **Quadratic Colless index.** The quadratic Colless index of a rooted binary tree is the sum,
over its internal vertices, of the squares of their balance values, the balance value of an
internal vertex being the absolute difference between the numbers of leaves below its two children.

Source: K. Bartoszek, T. M. Coronado, A. Mir and F. Rosselló, "Squaring within the Colless index
yields a better balance index", Mathematical Biosciences 331 (2021), 108503,
https://doi.org/10.1016/j.mbs.2020.108503; numbering of arXiv:2007.14731v1 (2020), by T. M.
Coronado, A. Mir and F. Rosselló (the version read), https://doi.org/10.48550/arXiv.2007.14731:
Section 3 (p. 5). -/
def quadraticCollessIndex {α : Type*} {X : Finset α} : RootedBinaryTree X → ℕ :=
  RootedBinaryTree.lift (fun t => (t.balanceValues.map (· ^ 2)).sum)
    (fun h => by rw [balanceValues_swap h])

/-- **Caterpillar.** A planar rooted binary tree is a caterpillar when it is a single leaf, or when
one of the two subtrees of its root is a single leaf and the other is a caterpillar.

Source: K. Bartoszek, T. M. Coronado, A. Mir and F. Rosselló, "Squaring within the Colless index
yields a better balance index", Mathematical Biosciences 331 (2021), 108503,
https://doi.org/10.1016/j.mbs.2020.108503; numbering of arXiv:2007.14731v1 (2020), by T. M.
Coronado, A. Mir and F. Rosselló (the version read), https://doi.org/10.48550/arXiv.2007.14731:
the comb $K_n$, Section 2.1 (p. 4). -/
def IsCaterpillar {α : Type*} : PlaneTree α → Prop
  | .leaf _ => True
  | .node (.leaf _) r => IsCaterpillar r
  | .node l (.leaf _) => IsCaterpillar l
  | .node (.node _ _) (.node _ _) => False

/-- **Extremal values and moments of the quadratic Colless index** (Bartoszek, Coronado, Mir and
Rosselló 2021). Consider the rooted binary trees on the leaves $1, \dots, n$, and write $QC$ for the
quadratic Colless index and $C$ for the Colless index. Such a tree is *maximally balanced* when
each internal vertex has balance value $0$ or $1$, that is, splits its $k$ descendant leaves into
parts of sizes $\lceil k/2 \rceil$ and $\lfloor k/2 \rfloor$, and it is a *caterpillar* when it has
a drawing that is a caterpillar.

* *Examples.* On $7$ leaves, every caterpillar has $QC = 55$ and every maximally balanced tree
  has $QC = 2$.
* *Minimum.* For every $n \ge 1$ there is a maximally balanced tree, a tree has the least value
  of $QC$ exactly when it is maximally balanced, and a maximally balanced tree has $QC = C$.
* *Maximum.* For every $n \ge 1$ there is a caterpillar, a tree has the greatest value of $QC$
  exactly when it is a caterpillar, and a caterpillar has $QC = \binom n3 + \binom{n-1}3$.
* *Uniform model.* For every $n \ge 1$, with all the trees equally likely, and with
  $c_n = \binom{n+1}{2}$ and $R_n = \frac{(2n-2)!!}{(2n-3)!!}$, where $(-1)!! = 1$, $QC$ has
  mean $c_n R_n - n(2n-1)$ and variance
  $\frac{2}{15}(2n-1)(7n^2+9n-1) c_n - \frac{1}{8}(5n^2+n+2) c_n R_n - c_n^2 R_n^2$.
* *Yule model.* For every $n \ge 1$, with each tree weighted by its Yule probability
  $\frac{2^{n-1}}{n!} \prod_v \frac{1}{\kappa(v) - 1}$, the product over the internal vertices
  $v$, where $\kappa(v)$ is the number of leaves below $v$, and with $H_n = \sum_{i=1}^n 1/i$ and
  $H^{(2)}_n = \sum_{i=1}^n 1/i^2$, $QC$ has mean $n(n+1) - 2nH_n$ and variance
  $\frac13 n \left(n^3 - 8n^2 + 50n - 1 - 30H_n - 12nH^{(2)}_n\right)$.

Source: K. Bartoszek, T. M. Coronado, A. Mir and F. Rosselló, "Squaring within the Colless index
yields a better balance index", Mathematical Biosciences 331 (2021), 108503,
https://doi.org/10.1016/j.mbs.2020.108503; numbering of arXiv:2007.14731v1 (2020), by T. M.
Coronado, A. Mir and F. Rosselló (the version read), https://doi.org/10.48550/arXiv.2007.14731:
the maximally balanced trees (Section 2, p. 4), the definition of the index and the examples
(Section 3, p. 5), Lemma 2 (pp. 5–6), Theorem 3 (p. 6), Theorem 4 (pp. 6–7), Theorem 5 (p. 7) and
Theorem 6 (p. 8). -/
public theorem_wanted quadraticCollessIndex_extremal_and_moments :
    let maximallyBalanced : (n : ℕ) → RootedBinaryTree (Finset.Icc 1 n) → Prop := fun n T =>
      ∃ s : PlaneTree.On (Finset.Icc 1 n), (⟦s⟧ : RootedBinaryTree (Finset.Icc 1 n)) = T ∧
        ∀ b ∈ s.val.balanceValues, b ≤ 1
    let caterpillar : (n : ℕ) → RootedBinaryTree (Finset.Icc 1 n) → Prop := fun n T =>
      ∃ s : PlaneTree.On (Finset.Icc 1 n), (⟦s⟧ : RootedBinaryTree (Finset.Icc 1 n)) = T ∧
        IsCaterpillar s.val
    (∀ T, caterpillar 7 T → quadraticCollessIndex T = 55) ∧
    (∀ T, maximallyBalanced 7 T → quadraticCollessIndex T = 2) ∧
    ∀ n : ℕ, 1 ≤ n →
      ((∃ T, maximallyBalanced n T) ∧
        ∀ T, ((∀ T' : RootedBinaryTree (Finset.Icc 1 n),
              quadraticCollessIndex T ≤ quadraticCollessIndex T') ↔ maximallyBalanced n T) ∧
          (maximallyBalanced n T → quadraticCollessIndex T = RootedBinaryTree.collessIndex T)) ∧
      ((∃ T, caterpillar n T) ∧
        ∀ T, ((∀ T' : RootedBinaryTree (Finset.Icc 1 n),
              quadraticCollessIndex T' ≤ quadraticCollessIndex T) ↔ caterpillar n T) ∧
          (caterpillar n T → quadraticCollessIndex T = n.choose 3 + (n - 1).choose 3)) ∧
      (let N : ℝ := Nat.card (RootedBinaryTree (Finset.Icc 1 n))
        let mean : ℝ :=
          (∑' T : RootedBinaryTree (Finset.Icc 1 n), (quadraticCollessIndex T : ℝ)) / N
        let c : ℝ := ((n + 1).choose 2 : ℕ)
        let r : ℝ := (((2 * n - 2)‼ : ℕ) : ℝ) / (((2 * n - 3)‼ : ℕ) : ℝ)
        mean = c * r - n * (2 * n - 1) ∧
          (∑' T : RootedBinaryTree (Finset.Icc 1 n),
              ((quadraticCollessIndex T : ℝ) - mean) ^ 2) / N =
            2 / 15 * (2 * n - 1) * (7 * n ^ 2 + 9 * n - 1) * c -
              1 / 8 * (5 * n ^ 2 + n + 2) * c * r - c ^ 2 * r ^ 2) ∧
      (let mean : ℝ := ∑' T : RootedBinaryTree (Finset.Icc 1 n),
          yuleLaw (Finset.Icc 1 n) T * (quadraticCollessIndex T : ℝ)
        let H : ℝ := ∑ i ∈ Finset.Icc 1 n, 1 / (i : ℝ)
        let H₂ : ℝ := ∑ i ∈ Finset.Icc 1 n, 1 / (i : ℝ) ^ 2
        mean = n * (n + 1) - 2 * n * H ∧
          ∑' T : RootedBinaryTree (Finset.Icc 1 n),
              yuleLaw (Finset.Icc 1 n) T * ((quadraticCollessIndex T : ℝ) - mean) ^ 2 =
            1 / 3 * n * (n ^ 3 - 8 * n ^ 2 + 50 * n - 1 - 30 * H - 12 * n * H₂))

-- The caterpillar on the leaves `1, …, 7`, each internal vertex having a leaf as its first child.
private def caterpillar7 : PlaneTree ℕ :=
  .node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4)
    (.node (.leaf 5) (.node (.leaf 6) (.leaf 7))))))

-- The maximally balanced tree on the leaves `1, …, 7`: four leaves against three at the root.
private def balanced7 : PlaneTree ℕ :=
  .node (.node (.node (.leaf 1) (.leaf 2)) (.node (.leaf 3) (.leaf 4)))
    (.node (.node (.leaf 5) (.leaf 6)) (.leaf 7))

-- Both drawings have the leaves `1, …, 7`.
example : caterpillar7.leaves = (Finset.Icc 1 7).val ∧ balanced7.leaves = (Finset.Icc 1 7).val :=
  ⟨rfl, rfl⟩

-- The caterpillar on seven leaves is a caterpillar, with quadratic Colless index
-- `0 + 1 + 4 + 9 + 16 + 25 = 55`, the greatest value `C(7, 3) + C(6, 3)`.
example : IsCaterpillar caterpillar7 := by simp [IsCaterpillar, caterpillar7]

example : quadraticCollessIndex
    (⟦⟨caterpillar7, rfl⟩⟧ : RootedBinaryTree (Finset.Icc 1 7)) = 55 := by
  decide

example : Nat.choose 7 3 + Nat.choose 6 3 = 55 := by decide

-- The maximally balanced tree on seven leaves has balance values `0` and `1` only, and
-- quadratic Colless index `2`, equal to its Colless index.
example : ∀ b ∈ balanced7.balanceValues, b ≤ 1 := by decide

example : quadraticCollessIndex
      (⟦⟨balanced7, rfl⟩⟧ : RootedBinaryTree (Finset.Icc 1 7)) = 2 ∧
    RootedBinaryTree.collessIndex
      (⟦⟨balanced7, rfl⟩⟧ : RootedBinaryTree (Finset.Icc 1 7)) = 2 := by
  decide

-- The maximally balanced tree is not a caterpillar.
example : ¬ IsCaterpillar balanced7 := by simp [IsCaterpillar, balanced7]

-- On five leaves, a tree joining a fully balanced tree on four leaves to a leaf is neither
-- maximally balanced nor a caterpillar; its index `9` lies between `2` and
-- `14 = C(5, 3) + C(4, 3)`.
example : quadraticCollessIndex (⟦⟨.node (.node (.node (.leaf 1) (.leaf 2))
      (.node (.leaf 3) (.leaf 4))) (.leaf 5), rfl⟩⟧ : RootedBinaryTree (Finset.Icc 1 5)) = 9 := by
  decide

-- At `n = 3`, where all three trees have quadratic Colless index `1`, the uniform formulas give
-- mean `1` and variance `0`.
example : ((Nat.choose (3 + 1) 2 : ℕ) : ℝ) * ((((2 * 3 - 2)‼ : ℕ) : ℝ) / (((2 * 3 - 3)‼ : ℕ) : ℝ)) -
    3 * (2 * 3 - 1) = 1 := by
  norm_num [Nat.choose, Nat.doubleFactorial]

example :
    let c : ℝ := ((Nat.choose (3 + 1) 2 : ℕ) : ℝ)
    let r : ℝ := (((2 * 3 - 2)‼ : ℕ) : ℝ) / (((2 * 3 - 3)‼ : ℕ) : ℝ)
    2 / 15 * (2 * 3 - 1) * (7 * 3 ^ 2 + 9 * 3 - 1) * c - 1 / 8 * (5 * 3 ^ 2 + 3 + 2) * c * r -
      c ^ 2 * r ^ 2 = 0 := by
  norm_num [Nat.choose, Nat.doubleFactorial]

-- At `n = 3` the Yule formulas give mean `1` and variance `0` too.
example :
    let H : ℝ := ∑ i ∈ Finset.Icc 1 3, 1 / ((i : ℕ) : ℝ)
    let H₂ : ℝ := ∑ i ∈ Finset.Icc 1 3, 1 / ((i : ℕ) : ℝ) ^ 2
    (3 : ℝ) * (3 + 1) - 2 * 3 * H = 1 ∧
      1 / 3 * (3 : ℝ) * (3 ^ 3 - 8 * 3 ^ 2 + 50 * 3 - 1 - 30 * H - 12 * 3 * H₂) = 0 := by
  norm_num [Finset.sum_Icc_succ_top]

end WantedExt.Biology.QuadraticCollessIndexWanted
