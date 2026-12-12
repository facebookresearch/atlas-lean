/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Domains.Chemistry.BenzenoidsFullerenes.BenzenoidFullereneModels

/-!
# Zhang–Zhang Clar covering polynomial recursion theorem

The Clar covering polynomial of a benzenoid counts Clar covers by their number of hexagons; it
obeys a vertex-deletion recursion, is multiplicative over components, has constant term the
Kekulé count and degree the Clar number.

Subgraphs `G` of a benzenoid system `B` are subgraphs of its graph. A Clar cover of `G` (a
spanning subgraph whose components are single edges of `G` or hexagons of `B` with all six edges
in `G`) is recorded by its set of hexagon components together with the matching formed by its
single-edge components; the cover determines this pair and conversely.

Source: H. Zhang and F. Zhang, *The Clar covering polynomial of hexagonal systems I*, Discrete
Applied Mathematics 69 (1996), 147–167, https://doi.org/10.1016/0166-218x(95)00081-2.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Chemistry.BenzenoidsFullerenes

open Domains.Chemistry.BenzenoidsFullerenes

open Polynomial

/-- The set `𝓗(G)` of hexagons of `B` all six of whose edges lie in the subgraph `G`. -/
def hexagonsOf (B : BenzenoidSystem) (G : B.graph.Subgraph) : Set (ℤ × ℤ) :=
  {s | s ∈ B.hexagons ∧ B.hexagonEdgeSet s ⊆ G.edgeSet}

/-- The vertex set `V(s)` of the hexagon `s`, as a set of vertices of `B`. -/
def hexagonVertexSet (B : BenzenoidSystem) (s : ℤ × ℤ) : Set B.Vertex :=
  {v | v.1 ∈ hexagonVertices s}

/-- The Clar covers of a subgraph `G`: pairs `(S, N)` of a set `S` of pairwise vertex-disjoint
hexagons in `𝓗(G)` and a matching `N ≤ G` covering exactly the vertices of `G` not on the
hexagons of `S`; the Clar cover is the spanning subgraph formed by the hexagons of `S` and the
edges of `N`. -/
abbrev ClarCover (B : BenzenoidSystem) (G : B.graph.Subgraph) : Type :=
  {C : Finset (ℤ × ℤ) × B.graph.Subgraph //
    (∀ s ∈ C.1, s ∈ hexagonsOf B G) ∧
    (∀ s ∈ C.1, ∀ t ∈ C.1, s ≠ t → Disjoint (hexagonVertices s) (hexagonVertices t)) ∧
    C.2 ≤ G ∧ C.2.IsMatching ∧
    C.2.verts = {v | v ∈ G.verts ∧ ∀ s ∈ C.1, v.1 ∉ hexagonVertices s}}

/-- The Clar covering polynomial `ζ(G; x) = ∑_C x^{h(C)}`, summed over Clar covers `C` of `G`,
where `h(C)` is the number of hexagon components; the coefficient of `x^k` is the number of
Clar covers with `k` hexagons (no cover has more hexagons than `B`).

Source: H. Zhang and F. Zhang, Discrete Applied Mathematics 69 (1996), 147–167,
https://doi.org/10.1016/0166-218x(95)00081-2. -/
noncomputable def clarCoveringPolynomial (B : BenzenoidSystem) (G : B.graph.Subgraph) : ℕ[X] :=
  ∑ k ∈ Finset.range (B.hexagons.card + 1),
    Polynomial.C (Nat.card {C : ClarCover B G // C.1.1.card = k}) * X ^ k

open BenzenoidSystem

/-- Zhang–Zhang, part 1: `ζ(∅) = 1`; `ζ(G) = 0` if `G` has an isolated vertex; and `ζ` is
multiplicative over vertex-disjoint unions.

Source: H. Zhang and F. Zhang, Discrete Applied Mathematics 69 (1996), 147–167,
https://doi.org/10.1016/0166-218x(95)00081-2. -/
public theorem_wanted clarCoveringPolynomial_basic (B : BenzenoidSystem) :
    clarCoveringPolynomial B ⊥ = 1 ∧
      (∀ G : B.graph.Subgraph, (∃ v ∈ G.verts, ∀ w, ¬ G.Adj v w) →
        clarCoveringPolynomial B G = 0) ∧
      ∀ G₁ G₂ : B.graph.Subgraph, Disjoint G₁.verts G₂.verts →
        clarCoveringPolynomial B (G₁ ⊔ G₂) =
          clarCoveringPolynomial B G₁ * clarCoveringPolynomial B G₂

/-- Zhang–Zhang, part 2: for every vertex `u` of `G`,
`ζ(G) = ∑_{uw ∈ E(G)} ζ(G - u - w) + x ∑_{s ∈ 𝓗(G), u ∈ V(s)} ζ(G - V(s))`.

Source: H. Zhang and F. Zhang, Discrete Applied Mathematics 69 (1996), 147–167,
https://doi.org/10.1016/0166-218x(95)00081-2. -/
public theorem_wanted clarCoveringPolynomial_recursion (B : BenzenoidSystem)
    (G : B.graph.Subgraph) (u : B.Vertex) (hu : u ∈ G.verts) :
    clarCoveringPolynomial B G =
      (∑ᶠ w ∈ {w : B.Vertex | G.Adj u w}, clarCoveringPolynomial B (G.deleteVerts {u, w})) +
        X * ∑ᶠ s ∈ {s : ℤ × ℤ | s ∈ hexagonsOf B G ∧ u.1 ∈ hexagonVertices s},
          clarCoveringPolynomial B (G.deleteVerts (hexagonVertexSet B s))

/-- Zhang–Zhang, part 3: if `u` has exactly the two neighbours `v ≠ w` in `G` and lies in
exactly one hexagon `s ∈ 𝓗(G)`, then `ζ(G) = ζ(G - u - v) + ζ(G - u - w) + x ζ(G - V(s))`.

Source: H. Zhang and F. Zhang, Discrete Applied Mathematics 69 (1996), 147–167,
https://doi.org/10.1016/0166-218x(95)00081-2. -/
public theorem_wanted clarCoveringPolynomial_degreeTwo (B : BenzenoidSystem)
    (G : B.graph.Subgraph) (u v w : B.Vertex) (s : ℤ × ℤ) (hvw : v ≠ w)
    (hN : ∀ x : B.Vertex, G.Adj u x ↔ x = v ∨ x = w) (hs : s ∈ hexagonsOf B G)
    (hus : u.1 ∈ hexagonVertices s)
    (huniq : ∀ t ∈ hexagonsOf B G, u.1 ∈ hexagonVertices t → t = s) :
    clarCoveringPolynomial B G =
      clarCoveringPolynomial B (G.deleteVerts {u, v}) +
        clarCoveringPolynomial B (G.deleteVerts {u, w}) +
        X * clarCoveringPolynomial B (G.deleteVerts (hexagonVertexSet B s))

/-- Zhang–Zhang, part 4: for a benzenoid system `B`, `ζ(B; 0) = K(B)` and `ζ(B; 1)` is the
number of Clar covers; if `K(B) > 0` then `deg ζ(B) = Cl(B)` and the leading coefficient is the
number of Clar covers with `Cl(B)` hexagons, which equals
`∑_𝒮 K(B - ⋃_{s ∈ 𝒮} V(s))` over the Clar sets `𝒮` of size `Cl(B)`.

Source: H. Zhang and F. Zhang, Discrete Applied Mathematics 69 (1996), 147–167,
https://doi.org/10.1016/0166-218x(95)00081-2. -/
public theorem_wanted clarCoveringPolynomial_benzenoid (B : BenzenoidSystem) :
    (clarCoveringPolynomial B ⊤).eval 0 = kekuleCount B.graph ∧
      (clarCoveringPolynomial B ⊤).eval 1 = Nat.card (ClarCover B ⊤) ∧
      (0 < kekuleCount B.graph →
        (clarCoveringPolynomial B ⊤).natDegree = B.clarNumber ∧
          (clarCoveringPolynomial B ⊤).leadingCoeff =
            Nat.card {C : ClarCover B ⊤ // C.1.1.card = B.clarNumber} ∧
          (clarCoveringPolynomial B ⊤).leadingCoeff =
            ∑ᶠ S ∈ {S : Finset (ℤ × ℤ) | B.IsClarSet S ∧ S.card = B.clarNumber},
              kekuleCount (B.graph.induce (B.remainingVertices S)))

/-- Benzene and naphthalene: `ζ = 2 + x` for a benzenoid system with one hexagon and
`ζ = 3 + 2 x` for one with two hexagons.

Source: H. Zhang and F. Zhang, Discrete Applied Mathematics 69 (1996), 147–167,
https://doi.org/10.1016/0166-218x(95)00081-2. -/
public theorem_wanted clarCoveringPolynomial_benzene_naphthalene (B : BenzenoidSystem) :
    (B.hexagons.card = 1 → clarCoveringPolynomial B ⊤ = 2 + X) ∧
      (B.hexagons.card = 2 → clarCoveringPolynomial B ⊤ = 3 + 2 * X)

end WantedExt.Chemistry.BenzenoidsFullerenes
