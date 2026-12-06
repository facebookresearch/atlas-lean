/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialSet.RealizationPresentation
import MathlibExt.AlgebraicTopology.SimplicialSet.BoundaryDesc
import MathlibExt.AlgebraicTopology.TopologicalSpace.SimplicialRealization.PointSet.RealizedBoundaryZeroRangeEmpty

open CategoryTheory
open scoped Simplicial

universe u

-- Every point of realization has a representative in a nondegenerate simplex.
example (T : SSet.{u}) (t : SSet.toTop.obj T) :
    ∃ (s : T.N) (x : Convexity.StdSimplex ℝ (Fin (s.dim + 1))),
      SSet.sigmaToTop (T := T) ⟨s, x⟩ = t := by
  obtain ⟨p, hp⟩ := SSet.surjective_sigmaToTop T t
  exact ⟨p.1, p.2, hp⟩

-- Compatible face maps glue with all restriction equations retained.
example {n : ℕ} {X : SSet.{u}} (faces : Fin (n + 2) → ((Δ[n] : SSet.{u}) ⟶ X))
    (hf : SSet.boundary.IsCompatible faces) :
    ∃ g : (SSet.boundary (n + 1) : SSet.{u}) ⟶ X,
      ∀ j : Fin (n + 2), SSet.boundary.ι j ≫ g = faces j :=
  ⟨hf.desc, fun j => hf.ι_desc j⟩

-- The realized zero boundary has no points.
example : IsEmpty (SSet.toTop.obj (SSet.boundary.{u} 0)) := by
  refine ⟨fun x => ?_⟩
  have h : (SSet.toTop.map (SSet.boundary.{u} 0).ι).hom x ∈
      Set.range (SSet.toTop.map (SSet.boundary.{u} 0).ι).hom :=
    Set.mem_range_self x
  rw [realizedBoundaryZero_range_empty] at h
  exact h
