/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Polytope.Faces
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# The polynomial Hirsch conjecture

The open question, posed by Santos, whether one polynomial bounds the graph diameter of every
convex polytope in terms of its number of facets.

Source: F. Santos, "A counterexample to the Hirsch conjecture", *Annals of Mathematics* (2) 176
(2012), 383–412, Section 1, Lemma 1.1 and Conjecture 1.3, with the locators of arXiv:1006.2814v3.
https://doi.org/10.4007/annals.2012.176.1.7
-/

@[expose] public section

namespace MathlibExt.Geometry.Polytope

/-- **The polynomial Hirsch conjecture.** The proposition that there is a single polynomial `p`
with natural coefficients such that, for every `n` and every finite set `s` of points of
`EuclideanSpace ℝ (Fin n)`, the diameter of the ordinary vertex–edge graph of the polytope
`conv s` is at most `p` evaluated at the number of facets of that polytope.

The polytope's vertices are the extreme points of `conv s` and its edges are its one-dimensional
faces, as `MathlibExt.Geometry.Polytope.graph` has it, and `SimpleGraph.ediam` is the supremum of
the distances between its vertices: the largest number of edges needed to go from one vertex to
another. The facets are the nonempty faces of dimension one less than the polytope's own, counted
by `faceNumber s (dim s - 1)`.

Conventions that fix the degenerate cases, all of which the quantifiers include. Natural
subtraction gives `dim s - 1 = 0` when `dim s = 0`, so for a single point, and for the empty set,
the count is of the nonempty faces of dimension `0` rather than of facets: `1` for a point and `0`
for the empty set. `SimpleGraph.ediam` is `⊤` on a graph that is not connected, and the bound then
fails for every `p`; this weakens nothing, since the graph of a nonempty polytope is connected by
Balinski's theorem (`MathlibExt.Geometry.Polytope.GraphWanted.balinski`), and the graph of the
empty polytope has no vertices, which makes its `ediam` `0`.

Taking the coefficients in `ℕ` is no restriction: a polynomial with real coefficients that bounds
the diameter on the facet counts is dominated there by the polynomial whose coefficients are the
suprema of its own with `0`, rounded up.

Every polytope is covered, although the ambient spaces here are the `EuclideanSpace ℝ (Fin n)`:
a polytope of a real vector space spans a finite-dimensional affine subspace, an affine
isomorphism carries it to a polytope of some `EuclideanSpace ℝ (Fin n)`, and such an isomorphism
preserves both the graph and the face dimensions, hence the diameter and the number of facets.

Santos states the conjecture for the diameter of "every polytope with `n` facets", with one
polynomial for all dimensions at once, and writes, of the quasi-polynomial bound of Kalai and
Kleitman and the bound linear in each fixed dimension, that "In particular, no polynomial upper
bound is known". A polynomial bound for each fixed dimension on its own would therefore not
settle the conjecture, which asks for a single polynomial; that reading is not Santos's wording.

Source: F. Santos, "A counterexample to the Hirsch conjecture", *Annals of Mathematics* (2) 176
(2012), 383–412, Section 1, Conjecture 1.3, with the definition of the diameter of a polytope in
Lemma 1.1 and the known general bounds in the paragraph before Conjecture 1.3; the locators are
those of arXiv:1006.2814v3. https://doi.org/10.4007/annals.2012.176.1.7 -/
def polynomialHirschConjecture : Prop :=
  ∃ p : Polynomial ℕ, ∀ (n : ℕ) (s : Finset (EuclideanSpace ℝ (Fin n))),
    (graph s).ediam ≤ ((p.eval (faceNumber s (dim s - 1)) : ℕ) : ℕ∞)

end MathlibExt.Geometry.Polytope
