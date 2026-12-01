/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/BipartiteCrossing.lean` (OpenAI, https://github.com/openai/math),
revision `3344da59991ed94f9ba711217b29c1d760badfa6`.
Upstream attribution: OpenAI (the source file has no separate copyright notice).
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (as listed in `lean/formalization.yaml`).
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Mathlib.Topology.Path

/-!
# The Zarankiewicz crossing-number formula

The drawing model is ordinary plane drawings by simple continuous arcs, not two-layer drawings
or straight-line grid drawings. Crossings are distinct points of the plane, not edge pairs.
-/

namespace WantedExt.GraphTheory.CompleteBipartiteOrdinaryCrossing

private abbrev Plane := ℝ × ℝ
private abbrev Vertex (m n : ℕ) := Fin m ⊕ Fin n
private abbrev Edge (m n : ℕ) := Fin m × Fin n

private structure Drawing (m n : ℕ) where
  vertex : Vertex m n → Plane
  distinctVertices : Function.Injective vertex
  edge : ∀ e : Edge m n, Path (vertex (.inl e.1)) (vertex (.inr e.2))
  simpleEdge : ∀ e, Function.Injective (edge e)
  avoidsVertices : ∀ e u, u ∈ Set.Ioo (0 : unitInterval) 1 → ∀ v, edge e u ≠ vertex v

private def Drawing.interior {m n : ℕ} (D : Drawing m n) (e : Edge m n) : Set Plane :=
  D.edge e '' Set.Ioo (0 : unitInterval) 1

private def Drawing.crossingPoints {m n : ℕ} (D : Drawing m n) : Set Plane :=
  {p | ∃ e f : Edge m n, e ≠ f ∧ p ∈ D.interior e ∧ p ∈ D.interior f}

-- The equalities describe the whole local traces in the chart, not just the tangents at `p`.
private def isProperCrossing (A B : Set Plane) (p : Plane) : Prop :=
  ∃ h : OpenPartialHomeomorph Plane Plane,
    p ∈ h.source ∧ h p = (0, 0) ∧
    h '' (A ∩ h.source) = h.target ∩ {q | q.2 = 0} ∧
    h '' (B ∩ h.source) = h.target ∩ {q | q.1 = 0}

private structure AdmissibleDrawing (m n : ℕ) extends Drawing m n where
  finiteCrossings : toDrawing.crossingPoints.Finite
  properCrossings : ∀ e f, e ≠ f → ∀ p,
    p ∈ toDrawing.interior e → p ∈ toDrawing.interior f →
      isProperCrossing (toDrawing.interior e) (toDrawing.interior f) p
  noTripleCrossings : ∀ e f g, e ≠ f → e ≠ g → f ≠ g →
    toDrawing.interior e ∩ toDrawing.interior f ∩ toDrawing.interior g = ∅

private noncomputable def AdmissibleDrawing.crossings {m n : ℕ} (D : AdmissibleDrawing m n) :
    ℕ := D.finiteCrossings.toFinset.card

private def axisPairs (r : ℕ) : ℕ := (r / 2) * ((r - 1) / 2)

/-- For positive `m, n`, an admissible drawing of `K_{m,n}` attains
`⌊m/2⌋ ⌊(m-1)/2⌋ ⌊n/2⌋ ⌊(n-1)/2⌋` crossings, and no admissible drawing has fewer.
The two edge interiors at each crossing are locally straightened to the two axes in an open
chart. Adjacent edges can have proper interior crossings. Different meeting points of one pair
of edges are counted separately; there are no triple crossings.

This is the equality predicted by Zarankiewicz's conjecture. OpenAI's September 23, 2026
preprint [*The crossing number of complete bipartite graphs*][paper] claims it as Theorem 1.1
(§1; attainment in §5.1, lower bound in §5.2–5.3). This is a wanted statement, not a Lean
proof. The [pinned comparator][model] specifies the drawing model.

[paper]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-crossing-number-of-complete-bipartite-graphs-September-23-2026/paper.pdf
[model]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BipartiteCrossing.lean#L19-L58 -/
public theorem_wanted completeBipartiteOrdinaryCrossingNumber (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) :
    (∃ D : AdmissibleDrawing m n, D.crossings = axisPairs m * axisPairs n) ∧
    (∀ D : AdmissibleDrawing m n, axisPairs m * axisPairs n ≤ D.crossings)

end WantedExt.GraphTheory.CompleteBipartiteOrdinaryCrossing
