/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib
public import WantedExt.Geometry.PlatonicClassificationWanted

@[expose] public section

namespace MathlibExt.Geometry.EquiprojectivePolyhedraWanted

open MathlibExt.Geometry.PlatonicClassificationWanted.Geometry.PlatonicClassification
open scoped Topology InnerProductSpace

def IsFacet (P : ConvexPolytope 3) (F : Set (E 3)) : Prop :=
  P.IsFace F ∧ ConvexPolytope.faceDim F = 2

def IsAdmissible (P : ConvexPolytope 3) (u : E 3) : Prop :=
  ‖u‖ = 1 ∧ ∀ F : Set (E 3), IsFacet P F → u ∉ vectorSpan ℝ F

noncomputable def proj (u : E 3) (x : E 3) : E 3 := x - ⟪x, u⟫_ℝ • u

def sides (P : ConvexPolytope 3) (u : E 3) : Set (Set (E 3)) :=
  {F | IsExposed ℝ ((proj u) '' P.toSet) F ∧ F.Nonempty ∧ ConvexPolytope.faceDim F = 1}

def IsKEquiprojective (P : ConvexPolytope 3) (k : ℕ) : Prop :=
  P.IsFullDim ∧ 3 ≤ k ∧ ∀ u : E 3, IsAdmissible P u → (sides P u).encard = k

def IsEquiprojective (P : ConvexPolytope 3) : Prop :=
  ∃ k, IsKEquiprojective P k

/-- **k-equiprojective convex polyhedra.** For $k \in \mathbb{N}$, `equiprojectivePolyhedra k`
is the set of full-dimensional convex polytopes $P \subset \mathbb{R}^3$ that are
$k$-equiprojective: $3 \le k$ and, for every unit direction $u$ with $u \cdot n_f \ne 0$ for
each facet normal $n_f$ (i.e. $u$ outside the direction subspace of every facet), the
orthogonal projection $\pi_u(P)$ onto $u^\perp$, $\pi_u(x) = x - (x \cdot u)u$, has exactly
$k$ sides (1-dimensional exposed faces). A polytope is equiprojective when it belongs to
this set for some $k$. This makes no assertion about inadmissible directions.

Source: M. Hasan and A. Lubiw, Equiprojective polyhedra, Computational Geometry 40 (2008),
148-155 (https://doi.org/10.1016/j.comgeo.2007.05.002); The Open Problems Project, problem 76
(https://topp.openproblem.net/p76). -/
public def_wanted equiprojectivePolyhedra (k : ℕ) :
    {S : Set (ConvexPolytope 3) // ∀ P, P ∈ S ↔ IsKEquiprojective P k}

end MathlibExt.Geometry.EquiprojectivePolyhedraWanted
