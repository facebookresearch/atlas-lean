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
  P.IsFace F ∧ ConvexPolytope.faceDim F + 1 = P.dim

def IsAdmissible (P : ConvexPolytope 3) (u : E 3) : Prop :=
  ‖u‖ = 1 ∧ ∀ F : Set (E 3), IsFacet P F → u ∉ vectorSpan ℝ F

noncomputable def proj (u : E 3) (x : E 3) : E 3 := x - (⟪x, u⟫_ℝ / ‖u‖ ^ 2) • u

def sides (P : ConvexPolytope 3) (u : E 3) : Set (Set (E 3)) :=
  {F | IsExposed ℝ ((proj u) '' P.toSet) F ∧ F.Nonempty ∧ ConvexPolytope.faceDim F = 1}

/-- A convex polytope in real three-space is $k$-equiprojective if it is full-dimensional, $k$ is a
natural number at least three, and for every unit direction not parallel to any facet plane, its
orthogonal projection onto the perpendicular plane has exactly $k$ sides. Sides are the
one-dimensional exposed faces of the projected polygon.

Source: M. Hasan and A. Lubiw, Equiprojective polyhedra, Computational Geometry 40 (2008),
148-155 (https://doi.org/10.1016/j.comgeo.2007.05.002); The Open Problems Project, problem 76
(https://topp.openproblem.net/p76). -/
def IsKEquiprojective (P : ConvexPolytope 3) (k : ℕ) : Prop :=
  P.IsFullDim ∧ 3 ≤ k ∧ ∀ u : E 3, IsAdmissible P u → (sides P u).encard = k

def IsEquiprojective (P : ConvexPolytope 3) : Prop :=
  ∃ k, IsKEquiprojective P k

end MathlibExt.Geometry.EquiprojectivePolyhedraWanted
