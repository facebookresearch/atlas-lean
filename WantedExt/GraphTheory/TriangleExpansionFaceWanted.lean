/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:
openai/math, lean/ComparatorChallenges/TriangleFace.lean (3344da59991ed94f9ba711217b29c1d760badfa6).
No copyright holder is stated in the source file.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in lean/formalization.yaml).
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Convex.MinimalFace
public import MathlibExt.Combinatorics.EndpointMapMultigraph.TriangleExpansion

/-!
# The perfect-matching face under triangle expansion

The statement below uses labelled multigraphs, so parallel edges retain independent coordinates.
The face is cut out by the single condition that the mass across the new triangle's boundary is
one. The proved coordinate and endpoint facts are in the triangle expansion module.

## References

* OpenAI, [*Entropy and Face Dimension of the Perfect-Matching Polytope*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Entropy-and-Face-Dimension-of-the-Perfect-Matching-Polytope-September-23-2026/main.pdf), 2026, §5.1 and Lemma 5.1.
* OpenAI, `OAI.TriangleFace198.triangle_expansion_face` in
  [TriangleFace.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/TriangleFace.lean#L169-L186).
-/

public section

namespace EndpointMapMultigraph.TriangleExpansion

/-- **Face correspondence under triangle expansion.** In a finite loopless labelled multigraph
with a perfect matching, the three edges at a degree-three vertex can be labelled by its new
triangle's tips. The extension preserves old coordinates and puts the edge coordinate at tip
`i` on the side opposite `i`. Its image on the old perfect-matching polytope is the convex
extreme subset of the new polytope with triangle-cut mass one. Restriction is a left inverse on
all old vectors and a right inverse on that face. The extension transports minimal faces and
preserves the constant `1/3` vector. -/
theorem_wanted face_correspondence {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (end₁ end₂ : E → V) (v : V) (loopless : ∀ e, end₁ e ≠ end₂ e)
    (degree_three : degreeWithin end₁ end₂ (Finset.univ : Finset E) v = 3)
    (matching : ∃ M : Finset E, IsLabelledPerfectMatching end₁ end₂ M) :
    ∃ labels : Labels end₁ end₂ v,
      let P := labelledPerfectMatchingPolytope end₁ end₂
      let P' := labelledPerfectMatchingPolytope
        (first end₁ end₂ v labels) (second end₁ end₂ v labels)
      let Q := cutOne end₁ end₂ v labels
      let f := extend end₁ end₂ v labels
      f '' P = Q ∧ Convex ℝ Q ∧ IsExtreme ℝ P' Q ∧
        (∀ x, restrict (f x) = x) ∧ (∀ y ∈ Q, f (restrict y) = y) ∧
        (∀ x e, f x (Sum.inl e) = x e) ∧
        (∀ x i, f x (Sum.inr i) = x (edgeAt end₁ end₂ v labels i)) ∧
        (∀ x, (∀ e, x e = (1 / 3 : ℝ)) → ∀ e, f x e = (1 / 3 : ℝ)) ∧
        (∀ x ∈ P, P'.minimalConvexFace (f x) = f '' P.minimalConvexFace x)

end EndpointMapMultigraph.TriangleExpansion
