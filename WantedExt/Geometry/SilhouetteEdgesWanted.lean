/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Geometry.EquiprojectivePolyhedraWanted
public import WantedExt.Geometry.CompensatingEdgeFacePairsWanted

@[expose] public section

namespace MathlibExt.Geometry.SilhouetteEdgesWanted

open MathlibExt.Geometry.PlatonicClassificationWanted.Geometry.PlatonicClassification
open MathlibExt.Geometry.EquiprojectivePolyhedraWanted
open MathlibExt.Geometry.CompensatingEdgeFacePairsWanted (IsPolyEdge IsOutwardNormal)
open scoped InnerProductSpace

def HasOppositeIncidentFacets (P : ConvexPolytope 3) (u : E 3) (e : Set (E 3)) : Prop :=
  ∃ f g : Set (E 3), ∃ n m : E 3,
    IsFacet P f ∧ IsFacet P g ∧ f ≠ g ∧ e ⊆ f ∧ e ⊆ g ∧
      IsOutwardNormal P f n ∧ IsOutwardNormal P g m ∧
        ⟪u, n⟫_ℝ * ⟪u, m⟫_ℝ < 0

/-- **Silhouette edges in an admissible view of a convex polyhedron.** Let $P$ be a
full-dimensional convex polytope in $\mathbb{R}^3$ and let $u$ be a unit direction not parallel
to any facet plane. Classify each facet $f$ by the sign of $u \cdot n_f$, using an outward
unit normal $n_f$: it is perpendicular to the direction space of $f$ and satisfies
$n_f \cdot (x-y) \le 0$ for every $x \in P$ and $y \in f$.

An edge is a nonempty exposed face of affine dimension one. Its entire orthogonal projection
is a side of the projected polygon if and only if its two distinct incident facets have
outward normals with inner products against $u$ of strictly opposite signs. Incidence means
that the edge is contained in the facet. Sides are the nonempty one-dimensional exposed
faces of the projected polytope. The map $e \mapsto \pi_u(e)$ gives a bijection between these
edges with opposite incident facets and the sides of the projected polygon.

Source: M. Hasan and A. Lubiw, *Equiprojective polyhedra*, Computational Geometry 40 (2008),
148–155 (https://doi.org/10.1016/j.comgeo.2007.05.002); also the authors' CCCG 2003 version,
pp. 47–50, opening of §3, the correspondence between shadow sides and edges incident to
one visible and one invisible facet. -/
public theorem_wanted silhouette_edges (P : ConvexPolytope 3) (u : E 3)
    (hP : P.IsFullDim) (hu : IsAdmissible P u) :
    (∀ e : Set (E 3), IsPolyEdge P e →
      ((proj u) '' e ∈ sides P u ↔ HasOppositeIncidentFacets P u e)) ∧
      Set.BijOn (fun e : Set (E 3) => (proj u) '' e)
        {e | IsPolyEdge P e ∧ HasOppositeIncidentFacets P u e} (sides P u)

end MathlibExt.Geometry.SilhouetteEdgesWanted
