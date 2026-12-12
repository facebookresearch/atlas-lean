/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EndpointMapMultigraph
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Submodularity and posimodularity of weighted cuts

Let `end₁ end₂ : E → V` be the endpoint maps of a multigraph with a finite edge type `E`, and let
`z : E → R` be nonnegative edge weights in an ordered additive commutative monoid. For a finite
vertex set `X`, write `z(δ(X)) = ∑ e ∈ EndpointMapMultigraph.cut end₁ end₂ X, z e` for the weight
of the edges with exactly one endpoint in `X`. Then for all finite vertex sets `A` and `B`,
`z(δ(A ∪ B)) + z(δ(A ∩ B)) ≤ z(δ(A)) + z(δ(B))` and
`z(δ(A \ B)) + z(δ(B \ A)) ≤ z(δ(A)) + z(δ(B))`.

## Main results

* `EndpointMapMultigraph.sum_cut_union_add_sum_cut_inter_le`: submodularity.
* `EndpointMapMultigraph.sum_cut_sdiff_add_sum_cut_sdiff_le`: posimodularity.

## Implementation notes

The proof counts edge by edge: each sum is rewritten as a sum over all edges of an indicator, and
for every edge the inequality depends only on which of `A` and `B` contain each of its two
endpoints. Loops never cross a cut, and parallel edges are distinct elements of `E`.

## References

* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
  University Press, 2011, numbering of the electronic edition on the authors' website (the
  version read): Lemma 11.22 (§11.3, p. 299), for real weights `z_e ≥ 0` on the edges of an
  undirected graph.
* L. C. Lau, R. Ravi and M. Singh, *Iterative Methods in Combinatorial Optimization*, Cambridge
  University Press, 2011, numbering of the draft of May 10, 2011, on L. C. Lau's website (the
  version read): Propositions 2.3.2 and 2.3.3, inequality (2.1) and Definition 2.3.4 (§2.3.1,
  pp. 26–27).
-/

public section

namespace EndpointMapMultigraph

/-- **Submodularity of weighted cuts of a multigraph.** Let $E$ be a finite set and
$\mathrm{end}_1, \mathrm{end}_2 : E \to V$ be maps, viewed as an undirected multigraph on $V$ in
which each edge $e \in E$ has endpoints $\mathrm{end}_1(e)$ and $\mathrm{end}_2(e)$, and let
$z : E \to R$ take values $z_e \ge 0$ in an ordered additive commutative monoid $R$. For a finite
set $X \subseteq V$ let $z(\delta(X))$ be the sum of $z_e$ over the edges $e$ with exactly one
endpoint in $X$. Then for all finite sets $A, B \subseteq V$,
$z(\delta(A \cup B)) + z(\delta(A \cap B)) \le z(\delta(A)) + z(\delta(B))$.

Source: D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
University Press, 2011, numbering of the electronic edition on the authors' website (the version
read): Lemma 11.22 (§11.3, p. 299), its first inequality, stated there for real weights
$z_e \ge 0$ on the edges of an undirected graph. -/
theorem sum_cut_union_add_sum_cut_inter_le {V E R : Type*} [DecidableEq V] [Fintype E]
    [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R] (end₁ end₂ : E → V) {z : E → R}
    (hz : ∀ e, 0 ≤ z e) (A B : Finset V) :
    ∑ e ∈ cut end₁ end₂ (A ∪ B), z e + ∑ e ∈ cut end₁ end₂ (A ∩ B), z e ≤
      ∑ e ∈ cut end₁ end₂ A, z e + ∑ e ∈ cut end₁ end₂ B, z e := by
  classical
  rw [← Fintype.sum_ite_mem (cut end₁ end₂ (A ∪ B)), ← Fintype.sum_ite_mem (cut end₁ end₂ (A ∩ B)),
    ← Fintype.sum_ite_mem (cut end₁ end₂ A), ← Fintype.sum_ite_mem (cut end₁ end₂ B),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have h0 := hz e
  simp only [mem_cut, Finset.mem_union, Finset.mem_inter]
  by_cases h1 : end₁ e ∈ A <;> by_cases h2 : end₁ e ∈ B <;> by_cases h3 : end₂ e ∈ A <;>
    by_cases h4 : end₂ e ∈ B <;>
    simp [h0, h1, h2, h3, h4, add_nonneg]

/-- **Posimodularity of weighted cuts of a multigraph.** Let $E$ be a finite set and
$\mathrm{end}_1, \mathrm{end}_2 : E \to V$ be maps, viewed as an undirected multigraph on $V$ in
which each edge $e \in E$ has endpoints $\mathrm{end}_1(e)$ and $\mathrm{end}_2(e)$, and let
$z : E \to R$ take values $z_e \ge 0$ in an ordered additive commutative monoid $R$. For a finite
set $X \subseteq V$ let $z(\delta(X))$ be the sum of $z_e$ over the edges $e$ with exactly one
endpoint in $X$. Then for all finite sets $A, B \subseteq V$,
$z(\delta(A \setminus B)) + z(\delta(B \setminus A)) \le z(\delta(A)) + z(\delta(B))$.

Source: D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
University Press, 2011, numbering of the electronic edition on the authors' website (the version
read): Lemma 11.22 (§11.3, p. 299), its second inequality, stated there for real weights
$z_e \ge 0$ on the edges of an undirected graph. -/
theorem sum_cut_sdiff_add_sum_cut_sdiff_le {V E R : Type*} [DecidableEq V] [Fintype E]
    [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R] (end₁ end₂ : E → V) {z : E → R}
    (hz : ∀ e, 0 ≤ z e) (A B : Finset V) :
    ∑ e ∈ cut end₁ end₂ (A \ B), z e + ∑ e ∈ cut end₁ end₂ (B \ A), z e ≤
      ∑ e ∈ cut end₁ end₂ A, z e + ∑ e ∈ cut end₁ end₂ B, z e := by
  classical
  rw [← Fintype.sum_ite_mem (cut end₁ end₂ (A \ B)), ← Fintype.sum_ite_mem (cut end₁ end₂ (B \ A)),
    ← Fintype.sum_ite_mem (cut end₁ end₂ A), ← Fintype.sum_ite_mem (cut end₁ end₂ B),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have h0 := hz e
  simp only [mem_cut, Finset.mem_sdiff]
  by_cases h1 : end₁ e ∈ A <;> by_cases h2 : end₁ e ∈ B <;> by_cases h3 : end₂ e ∈ A <;>
    by_cases h4 : end₂ e ∈ B <;>
    simp [h0, h1, h2, h3, h4, add_nonneg]

end EndpointMapMultigraph
