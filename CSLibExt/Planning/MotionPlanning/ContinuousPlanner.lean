/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.CompactOpen

/-!
# Continuous motion planners and contractibility

The free path space has the compact-open topology. A motion planner is a continuous choice of a
path with specified endpoints, or equivalently a continuous section of endpoint evaluation.

## Reference

* M. Farber, *Topological Complexity of Motion Planning*, Discrete & Computational Geometry
  29(2) (2003), 211–221, Theorem 1, [doi:10.1007/s00454-002-0760-9](https://doi.org/10.1007/s00454-002-0760-9).
-/

@[expose] public section

open scoped unitInterval
open ContinuousMap

namespace Cslib.Planning.MotionPlanning

/-- A global continuous motion planner on `X` is a continuous map from pairs of points to the
free path space `C(I, X)`, with its compact-open topology. Its value on `(a,b)` must underlie a
`Path a b`, that is, it must evaluate to `a` at zero and `b` at one.
Source: Farber (2003), §1, p. 212. -/
def HasContinuousMotionPlanner (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ s : C(X × X, C(I, X)), ∀ a b : X, ∃ p : Path a b, p.toContinuousMap = s (a, b)

/-- A nonempty path-connected space admits a single global continuous motion planner if and only
if it is contractible. Path-connectedness supplies the basepoint for the forward direction; the
proof does not otherwise use it. Source: Farber (2003), Theorem 1. -/
theorem hasContinuousMotionPlanner_iff_contractible (X : Type*) [TopologicalSpace X]
    [PathConnectedSpace X] : HasContinuousMotionPlanner X ↔ ContractibleSpace X := by
  rw [contractible_iff_id_nullhomotopic]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    have hs₀ (a b : X) : s (a, b) 0 = a := by
      obtain ⟨p, hp⟩ := hs a b
      rw [← hp]
      exact p.source
    have hs₁ (a b : X) : s (a, b) 1 = b := by
      obtain ⟨p, hp⟩ := hs a b
      rw [← hp]
      exact p.target
    let d : C(I × X, (X × X) × I) :=
      (ContinuousMap.snd.prodMk (ContinuousMap.const _ x₀)).prodMk ContinuousMap.fst
    exact ⟨x₀, ⟨{
      toContinuousMap := s.uncurry.comp d
      map_zero_left := fun a => hs₀ a x₀
      map_one_left := fun a => hs₁ a x₀ }⟩⟩
  · rintro ⟨x₀, ⟨H⟩⟩
    let H₁ : Homotopy (ContinuousMap.fst : C(X × X, X)) (ContinuousMap.const _ x₀) :=
      (H.compContinuousMap ContinuousMap.fst).cast (by ext; rfl) (by ext; rfl)
    let H₂ : Homotopy (ContinuousMap.snd : C(X × X, X)) (ContinuousMap.const _ x₀) :=
      (H.compContinuousMap ContinuousMap.snd).cast (by ext; rfl) (by ext; rfl)
    let G := H₁.trans H₂.symm
    let s : C(X × X, C(I, X)) := (G.toContinuousMap.comp ContinuousMap.prodSwap).curry
    refine ⟨s, fun a b => ⟨⟨s (a, b), ?_, ?_⟩, rfl⟩⟩
    · change G (0, (a, b)) = a
      exact G.apply_zero (a, b)
    · change G (1, (a, b)) = b
      exact G.apply_one (a, b)

end Cslib.Planning.MotionPlanning
