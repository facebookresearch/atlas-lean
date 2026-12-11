/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EquiangularLines.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Equiangular families and Gram forms of graphs

Let $0 < \alpha < 1$ and $\mu = (1 - \alpha)/(2\alpha)$. The Gram matrix of unit vectors with
pairwise inner products $\pm\alpha$ is $2\alpha(\mu I - A_G + J/2)$, where $G$ joins the pairs
with inner product $-\alpha$; conversely a graph whose matrix $\mu I - A_G + J/2$ is positive
semidefinite of rank at most $d$ comes from such vectors in $\mathbb{R}^d$.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, *Equiangular lines with a fixed
angle*, Ann. of Math. (2) 194 (2021), 729–743, Lemma 3.1.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.EquiangularLines

open Matrix

/-- **Gram form of an equiangular family.** Let $0 < \alpha$ and let $w_i$ ($i \in V$) be unit
vectors in $\mathbb{R}^d$ with $|\langle w_i, w_j \rangle| = \alpha$ for $i \ne j$. With
$\mu = (1 - \alpha)/(2\alpha)$ and $G$ the graph of negative inner products, the matrix
$\mu I - A_G + J/2$ is positive semidefinite of rank at most $d$.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, *Equiangular lines with a fixed
angle*, Ann. of Math. (2) 194 (2021), Lemma 3.1. -/
theorem gramForm_negGraph {α : ℝ} (hα : 0 < α) {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → EuclideanSpace ℝ (Fin d)) (hw : ∀ i, ‖w i‖ = 1)
    (hwα : ∀ i j, i ≠ j → |inner ℝ (w i) (w j)| = α) :
    (gramForm (negGraph w α) ((1 - α) / (2 * α))).PosSemidef ∧
      (gramForm (negGraph w α) ((1 - α) / (2 * α))).rank ≤ d := by
  sorry

/-- **Equiangular family of a graph.** Let $0 < \alpha < 1$, $\mu = (1 - \alpha)/(2\alpha)$, and
let $G$ be a finite simple graph on $V$ whose matrix $\mu I - A_G + J/2$ is positive
semidefinite of rank at most $d$. Then there is a set of $|V|$ unit vectors in $\mathbb{R}^d$
with pairwise inner products $\pm\alpha$.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, *Equiangular lines with a fixed
angle*, Ann. of Math. (2) 194 (2021), Lemma 3.1. -/
theorem exists_finset_of_gramForm {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {d : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpsd : (gramForm G ((1 - α) / (2 * α))).PosSemidef)
    (hrank : (gramForm G ((1 - α) / (2 * α))).rank ≤ d) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin d)), s.card = Fintype.card V ∧ (∀ x ∈ s, ‖x‖ = 1) ∧
      (s : Set (EuclideanSpace ℝ (Fin d))).Pairwise fun x y => |inner ℝ x y| = α := by
  sorry

end MathlibExt.Combinatorics.EquiangularLines
