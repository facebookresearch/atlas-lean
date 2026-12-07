/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace MathlibExt.Logic.GraphMatricesNormBoundsWanted

open scoped Matrix.Norms.L2Operator

open Classical in
/-- The sign of an unordered ambient edge: present edges have sign `1`, absent edges `-1`. -/
noncomputable def edgeSign {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) : ℝ :=
  if e ∈ G.edgeSet then 1 else -1

open Classical in
/-- For a finite simple graph α with ordered boundary tuples U and V and an ambient simple graph G
on n vertices, the rows I and columns J are ordered tuples of distinct ambient vertices of the
lengths of U and V, respectively. The (I, J) entry sums over all injective vertex labelings σ of α
that send U to I and V to J in order. Each labeling contributes the product, over all edges of α, of
+1 if the image edge is present in G and −1 if it is absent. -/
noncomputable def graphMatrix {t u v : ℕ} (α : SimpleGraph (Fin t))
    (U : Fin u ↪ Fin t) (V : Fin v ↪ Fin t) (n : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin u ↪ Fin n) (Fin v ↪ Fin n) ℝ :=
  fun I J ↦ ∑ σ : Fin t ↪ Fin n,
    if (∀ i, σ (U i) = I i) ∧ (∀ j, σ (V j) = J j) then
      ∏ e ∈ α.edgeFinset, edgeSign G (Sym2.map σ e)
    else 0

/-- Removing a separator disconnects the two boundary tuples. Boundary vertices may belong
to the separator; a vertex common to both tuples must therefore be removed. -/
def IsSeparator {t u v : ℕ} (α : SimpleGraph (Fin t))
    (U : Fin u ↪ Fin t) (V : Fin v ↪ Fin t) (S : Finset (Fin t)) : Prop :=
  ∀ (i : Fin u) (j : Fin v) (hU : U i ∉ S) (hV : V j ∉ S),
    ¬ (α.induce {w | w ∉ S}).Reachable ⟨U i, hU⟩ ⟨V j, hV⟩

/-- The minimum cardinality of a boundary separator. The full vertex set is a separator. -/
noncomputable def minimumSeparatorSize {t u v : ℕ} (α : SimpleGraph (Fin t))
    (U : Fin u ↪ Fin t) (V : Fin v ↪ Fin t) : ℕ :=
  sInf {k | ∃ S : Finset (Fin t), IsSeparator α U V S ∧ S.card = k}

open Classical in
/-- Isolated vertices of the shape outside both distinguished tuples. -/
noncomputable def isolatedVertices {t u v : ℕ} (α : SimpleGraph (Fin t))
    (U : Fin u ↪ Fin t) (V : Fin v ↪ Fin t) : Finset (Fin t) :=
  Finset.univ.filter fun w ↦ α.IsIsolated w ∧ (∀ i, U i ≠ w) ∧ (∀ j, V j ≠ w)

/-- For each fixed finite shape, the Euclidean operator norm of its graph matrix under
`G(n, 1/2)` is at most a constant times a power of `log n` times
`n ^ ((t - minimumSeparatorSize + isolatedVertices.card) / 2)` with high probability.
Here high probability means that for every positive error tolerance, this bound fails with
probability at most that tolerance for all sufficiently large `n`; the constant and logarithmic
power depend only on the shape and its ordered boundary tuples. Separators may contain endpoints.

Sources: C. Jones, A. Potechin, G. Rajendran, M. Tulsiani, J. Xu, “Sum-of-Squares Lower Bounds for
Sparse Independent Set”, arXiv:2111.09250, §6.10, Theorem 6.60 for ordered tuples at `p = 1/2`;
Corollary 6.64 gives the related set-indexed bound with the isolated-vertex term, not this
ordered-tuple statement; K. Ahn, D. Medarametla, A. Potechin, “Graph matrices: norm bounds and
applications”, arXiv:1604.03423, Theorem 2.24; B. Barak, S. B. Hopkins, J. Kelner, P. K. Kothari, A.
Moitra, A. Potechin, “A nearly tight sum-of-squares lower bound for the planted clique problem”,
arXiv:1604.03084. -/
public theorem_wanted graphMatrix_norm_bound {t u v : ℕ} (α : SimpleGraph (Fin t))
    (U : Fin u ↪ Fin t) (V : Fin v ↪ Fin t) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        SimpleGraph.binomialRandom (Fin n) ⟨1 / 2, by norm_num⟩
          {G | C * (Real.log (n : ℝ)) ^ k *
            (n : ℝ) ^ (((t : ℝ) - (minimumSeparatorSize α U V : ℝ) +
              ((isolatedVertices α U V).card : ℝ)) / 2) < ‖graphMatrix α U V n G‖} ≤
          ENNReal.ofReal ε

end MathlibExt.Logic.GraphMatricesNormBoundsWanted
