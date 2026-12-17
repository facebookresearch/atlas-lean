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

Subgraphs $G$ of a benzenoid system $B$ are subgraphs of its graph, and a Clar cover of $G$ is
recorded by its set of hexagon components together with the matching formed by its single-edge
components.

## References

H. Zhang and F. Zhang, *The Clar covering polynomial of hexagonal systems I*, Discrete Applied
Mathematics 69 (1996), 147–167, https://doi.org/10.1016/0166-218x(95)00081-2 (not read;
unverified).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Chemistry.BenzenoidsFullerenes

open Domains.Chemistry.BenzenoidsFullerenes

open Polynomial

open BenzenoidSystem

/-- Zhang–Zhang, part 1: for a benzenoid system, $\zeta(G; x) = 1$ for the empty subgraph $G$;
$\zeta(G; x) = 0$ when $G$ has a vertex with no neighbour in $G$; and
$\zeta(G_1 \cup G_2; x) = \zeta(G_1; x)\,\zeta(G_2; x)$ when the subgraphs $G_1$ and $G_2$ have
disjoint vertex sets.

Source: H. Zhang and F. Zhang, *The Clar covering polynomial of hexagonal systems I*, Discrete
Applied Mathematics 69 (1996), 147–167, https://doi.org/10.1016/0166-218x(95)00081-2 (not read;
unverified). -/
public theorem_wanted clarCoveringPolynomial_basic (B : BenzenoidSystem) :
    clarCoveringPolynomial B ⊥ = 1 ∧
      (∀ G : B.graph.Subgraph, (∃ v ∈ G.verts, ∀ w, ¬ G.Adj v w) →
        clarCoveringPolynomial B G = 0) ∧
      ∀ G₁ G₂ : B.graph.Subgraph, Disjoint G₁.verts G₂.verts →
        clarCoveringPolynomial B (G₁ ⊔ G₂) =
          clarCoveringPolynomial B G₁ * clarCoveringPolynomial B G₂

/-- Zhang–Zhang, part 2: for every vertex $u$ of a subgraph $G$ of a benzenoid system,

$$\zeta(G) = \sum_{w :\, uw \in E(G)} \zeta(G - u - w) + x \sum_{s \in \mathcal H(G),\ u \in V(s)}
\zeta(G - V(s)),$$

where $\mathcal H(G)$ is the set of hexagons whose edges all lie in $G$ and $V(s)$ is the vertex
set of the hexagon $s$.

Source: H. Zhang and F. Zhang, *The Clar covering polynomial of hexagonal systems I*, Discrete
Applied Mathematics 69 (1996), 147–167, https://doi.org/10.1016/0166-218x(95)00081-2 (not read;
unverified). -/
public theorem_wanted clarCoveringPolynomial_recursion (B : BenzenoidSystem)
    (G : B.graph.Subgraph) (u : B.Vertex) (hu : u ∈ G.verts) :
    clarCoveringPolynomial B G =
      (∑ᶠ w ∈ {w : B.Vertex | G.Adj u w}, clarCoveringPolynomial B (G.deleteVerts {u, w})) +
        X * ∑ᶠ s ∈ {s : ℤ × ℤ | s ∈ hexagonsOf B G ∧ u.1 ∈ hexagonVertices s},
          clarCoveringPolynomial B (G.deleteVerts (hexagonVertexSet B s))

/-- Zhang–Zhang, part 3: if a vertex $u$ of a subgraph $G$ of a benzenoid system has exactly the
two neighbours $v \ne w$ in $G$ and lies on exactly one hexagon $s \in \mathcal H(G)$, then
$\zeta(G) = \zeta(G - u - v) + \zeta(G - u - w) + x\,\zeta(G - V(s))$.

Source: H. Zhang and F. Zhang, *The Clar covering polynomial of hexagonal systems I*, Discrete
Applied Mathematics 69 (1996), 147–167, https://doi.org/10.1016/0166-218x(95)00081-2 (not read;
unverified). -/
public theorem_wanted clarCoveringPolynomial_degreeTwo (B : BenzenoidSystem)
    (G : B.graph.Subgraph) (u v w : B.Vertex) (s : ℤ × ℤ) (hvw : v ≠ w)
    (hN : ∀ x : B.Vertex, G.Adj u x ↔ x = v ∨ x = w) (hs : s ∈ hexagonsOf B G)
    (hus : u.1 ∈ hexagonVertices s)
    (huniq : ∀ t ∈ hexagonsOf B G, u.1 ∈ hexagonVertices t → t = s) :
    clarCoveringPolynomial B G =
      clarCoveringPolynomial B (G.deleteVerts {u, v}) +
        clarCoveringPolynomial B (G.deleteVerts {u, w}) +
        X * clarCoveringPolynomial B (G.deleteVerts (hexagonVertexSet B s))

/-- Zhang–Zhang, part 4: for a benzenoid system $B$, with $\zeta(B)$ the Clar covering polynomial
of its whole graph: $\zeta(B; 0) = K(B)$; $\zeta(B; 1)$ is the number of Clar covers of $B$; and
if $K(B) > 0$, then $\zeta(B)$ has degree $\mathrm{Cl}(B)$ and its leading coefficient is the
number of Clar covers with $\mathrm{Cl}(B)$ hexagons, which equals
$\sum_{\mathcal S} K(B - V(\mathcal S))$ over the Clar sets $\mathcal S$ of size $\mathrm{Cl}(B)$.

Source: H. Zhang and F. Zhang, *The Clar covering polynomial of hexagonal systems I*, Discrete
Applied Mathematics 69 (1996), 147–167, https://doi.org/10.1016/0166-218x(95)00081-2 (not read;
unverified). -/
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

/-- Benzene and naphthalene: $\zeta(B) = 2 + x$ for a benzenoid system $B$ with one hexagon and
$\zeta(B) = 3 + 2x$ for one with two hexagons.

Source: H. Zhang and F. Zhang, *The Clar covering polynomial of hexagonal systems I*, Discrete
Applied Mathematics 69 (1996), 147–167, https://doi.org/10.1016/0166-218x(95)00081-2 (not read;
unverified). -/
public theorem_wanted clarCoveringPolynomial_benzene_naphthalene (B : BenzenoidSystem) :
    (B.hexagons.card = 1 → clarCoveringPolynomial B ⊤ = 2 + X) ∧
      (B.hexagons.card = 2 → clarCoveringPolynomial B ⊤ = 3 + 2 * X)

end WantedExt.Chemistry.BenzenoidsFullerenes
