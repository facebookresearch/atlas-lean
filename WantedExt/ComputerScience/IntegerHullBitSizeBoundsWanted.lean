/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.ComputerScience.IntegerHullBitSizeWanted

/-!
# Bit-size bounds for integer hulls

The wanted result says that the facet size and the vertex size of a rational polyhedron
`P ⊆ ℚ^n`, `n ≥ 1`, bound each other up to a factor `4n²` (the facet size by the vertex size
only for nonempty `P`), and that the vertex and facet sizes of its integer hull `P_I` are at most
`6n³` and `24n⁵` times the facet size of `P`.
-/

namespace Cslib.Semantics.LinearLoop

/-- **Bit-size bounds for integer hulls.** Let `n ≥ 1` and let `P ⊆ ℚ^n` be a rational
polyhedron, the solution set of a finite system `A x ≤ b` of rational inequalities. For
`Q ⊆ ℚ^n`, the facet size `‖Q‖_f = facetSize Q` is the least `φ ≥ n` such that
`Q = {x | A x ≤ b}` for a finite rational system each of whose inequalities has bit size
(`ineqBitSize`) at most `φ`. The vertex size `‖Q‖_v = vertexSize Q` is the least `ψ ≥ n` such
that `Q = conv{x₁, …, x_k} + cone{y₁, …, y_l}`, the convex hull of the `xᵢ` plus the cone of
nonnegative rational combinations of the `yⱼ`, with every `xᵢ` and `yⱼ` of bit size
(`vecBitSize`) at most `ψ`, the generators being integer vectors when `Q` is an integer
polyhedron (a rational polyhedron equal to its integer hull). Each size is `0` when no such
`φ` or `ψ` exists. Then

* `‖P‖_v ≤ 4n²‖P‖_f`;
* if `P` is nonempty, then `‖P‖_f ≤ 4n²‖P‖_v`;
* the integer hull `P_I = conv(P ∩ ℤ^n)`, the convex hull over `ℚ` of the integer points of
  `P`, satisfies `‖P_I‖_v ≤ 6n³‖P‖_f` and `‖P_I‖_f ≤ 24n⁵‖P‖_f`.

Only the second bound assumes that `P` is nonempty: the other three also cover `P = ∅` and an
empty `P_I`. Theorems 2.7 and 2.8 of the source are stated for every rational polyhedron in
`ℚ^n`, without the hypotheses `n ≥ 1` and, in the second bound, `P ≠ ∅`.

Source: A. M. Ben-Amram and S. Genaim, "Ranking functions for linear-constraint loops",
*Journal of the ACM* 61(4), Article 26, 2014, <https://doi.org/10.1145/2629488>, numbered as in
the journal version (the revised arXiv:1208.4041v4, <https://arxiv.org/abs/1208.4041v4>, keeps
this numbering and adds Lemma 5.31), Section 2.1, Theorems 2.7 and 2.8, quoting A. Schrijver,
*Theory of Linear and Integer Programming*, Wiley, 1986, Theorem 10.2 and Corollaries 17.1a and
17.1b (after Karp and Papadimitriou). -/
public theorem_wanted vertexSize_le_and_facetSize_le_and_integerHull_sizes_le {n : ℕ}
    (hn : 1 ≤ n) (P : Set (Fin n → ℚ)) (hP : IsRationalPolyhedron P) :
    vertexSize P ≤ 4 * n ^ 2 * facetSize P ∧
    (P.Nonempty → facetSize P ≤ 4 * n ^ 2 * vertexSize P) ∧
    vertexSize (integerHull P) ≤ 6 * n ^ 3 * facetSize P ∧
    facetSize (integerHull P) ≤ 24 * n ^ 5 * facetSize P

end Cslib.Semantics.LinearLoop
