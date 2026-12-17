/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Topology.UnitInterval

/-!
# Kekulé structures and plane drawings

Data used by the Dewar–Longuet-Higgins theorem: the numbers of Kekulé structures (perfect
matchings) of each parity of a bipartite graph whose two parts are labeled by
$\{1, \dots, m\}$, and drawings of a graph in the plane.

## References

* [I. Gutman and N. Trinajstić, *Graph theory and molecular orbitals. VIII. Kekulé structures and permutations*, Croat. Chem. Acta 45(4) (1973) 539–545 (pp. 540–542, Eqs. (3), (4), (9) and (12))](https://hrcak.srce.hr/file/290240#page=2)
-/

@[expose] public section

namespace Domains.Chemistry.SpectralMolecularGraphTheory

/-- **Signed counts of Kekulé structures.** Let $G$ be a graph whose vertices are split into a
finite set $S$ and its complement, labeled $S = \{u_1, \dots, u_m\}$ and
$V \setminus S = \{w_1, \dots, w_m\}$ by the given bijections. This is the number of permutations
$\sigma$ of $\{1, \dots, m\}$ of sign $s$ such that $u_i w_{\sigma(i)}$ is an edge of $G$ for every
$i$. When $G$ is bipartite with these parts, such permutations correspond to the perfect matchings
(Kekulé structures) $\{u_i w_{\sigma(i)}\}$, and the counts for $s = 1$ and $s = -1$ are the
numbers $K_+$ and $K_-$ of perfect matchings of each parity.

Source: M. J. S. Dewar and H. C. Longuet-Higgins (Proc. R. Soc. Lond. A 214, 1952), as cited in
[I. Gutman and N. Trinajstić, *Graph theory and molecular orbitals. VIII. Kekulé structures and permutations*, Croat. Chem. Acta 45(4) (1973) 539–545 (pp. 541–542, Eqs. (4), (9) and (12))](https://hrcak.srce.hr/file/290240#page=3),
where each Kekulé structure of an alternant hydrocarbon is a permutation of the $N/2$ starred
atoms and has a parity $\pm 1$, $K_+$ and $K_-$ being the numbers of each parity; the count through
permutations of $\{1, \dots, m\}$ under fixed labelings is set up here. -/
def kekuleSignCount {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {m : ℕ} (ePos : Fin m ≃ {v // v ∈ S}) (eNeg : Fin m ≃ {v // v ∉ S}) (s : ℤˣ) :
    ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
    Equiv.Perm.sign σ = s ∧ ∀ i : Fin m, G.Adj (ePos i).1 (eNeg (σ i)).1).card

/-- **Plane drawing of a graph.** A drawing of $G$ in the plane, identified with $\mathbb{C}$:
distinct points for the vertices and, for each edge $uv$, an injective continuous arc from the unit
interval $[0, 1]$ to the plane joining the points of $u$ and $v$, such that no arc meets a vertex
point except at its ends and two distinct arcs meet only at their ends.

Source: derived here. -/
structure PlaneDrawing {V : Type*} (G : SimpleGraph V) where
  /-- The point of each vertex. -/
  pos : V → ℂ
  /-- The arc of each edge, parametrized by the unit interval. -/
  arc : G.edgeSet → unitInterval → ℂ
  pos_injective : Function.Injective pos
  arc_continuous : ∀ e : G.edgeSet, Continuous (arc e)
  arc_injective : ∀ e : G.edgeSet, Function.Injective (arc e)
  arc_endpoints : ∀ e : G.edgeSet, Sym2.map pos (e : Sym2 V) = s(arc e 0, arc e 1)
  arc_avoids_vertices : ∀ (e : G.edgeSet) (t : unitInterval) (v : V),
    arc e t = pos v → t = 0 ∨ t = 1
  arcs_meet_at_ends : ∀ (e e' : G.edgeSet), e ≠ e' → ∀ t t' : unitInterval,
    arc e t = arc e' t' → t = 0 ∨ t = 1

/-- **Point set of a plane drawing.** The union of the vertex points and the edge arcs of a plane
drawing; the connected components of its complement are the faces of the drawing.

Source: derived here. -/
def PlaneDrawing.image {V : Type*} {G : SimpleGraph V} (D : PlaneDrawing G) : Set ℂ :=
  Set.range D.pos ∪ ⋃ e : G.edgeSet, Set.range (D.arc e)

end Domains.Chemistry.SpectralMolecularGraphTheory
