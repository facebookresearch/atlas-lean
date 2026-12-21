/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Bioinformatics.DevaneyChaosHPLattice

/-! # Tests for signed pivots and forward-safe fold streams -/

@[expose] public section

open HPLattice

-- A negative pivot at the second bond leaves the first bond alone and turns east to north.
example : vertices (pivot (fun _ ↦ 0 : Conformation 2) ⟨-2, by decide⟩) =
    [(0, 0), (1, 0), (1, 1)] := by
  simp only [vertices, List.ofFn_succ, List.ofFn_zero, List.scanl_cons, List.scanl_nil]
  rfl

-- At the first bond the entire tail rotates. The next instruction comes from the shifted stream.
example :
    let x : State 2 := (fun _ ↦ 0, fun t ↦ if t = 0 then ⟨1, by decide⟩ else ⟨-2, by decide⟩)
    vertices (foldingMap x).1 = [(0, 0), (0, -1), (0, -2)] ∧
      vertices (foldingMap (foldingMap x)).1 = [(0, 0), (0, -1), (1, -1)] := by
  constructor <;>
    simp only [vertices, List.ofFn_succ, List.ofFn_zero, List.scanl_cons, List.scanl_nil] <;> rfl

-- The intermediate state is admissible but not forward-safe. The very next iterate witnesses it.
example :
    let x : State 2 := (fun _ ↦ 0, fun _ ↦ ⟨2, by decide⟩)
    IsAdmissible (foldingMap x).1 ∧ foldingMap x ∉ forwardSafe 2 := by
  obtain ⟨_, _, ha, _, hbad⟩ := twoBond_pivot_collision
  exact ⟨ha, fun h ↦ hbad (h.2 1)⟩

-- The restricted self-map has a concrete fixed point: a straight chain and the no-fold stream.
example : ∃ y : forwardSafe 2, forwardSafeFoldingMap y = y := by
  let x : State 2 := (fun _ ↦ 0, fun _ ↦ ⟨0, by decide⟩)
  have hfix : foldingMap x = x := rfl
  have hs : IsSelfAvoiding x.1 := by
    change (vertices (fun _ ↦ 0 : Conformation 2)).Nodup
    rw [twoBond_pivot_collision.1]
    decide
  have ha : IsAdmissible x.1 := .single ⟨⟨⟨0, by decide⟩, rfl⟩, hs⟩
  have hx : x ∈ forwardSafe 2 := by
    refine ⟨ha, fun t ↦ ?_⟩
    rw [Function.iterate_fixed hfix t]
    exact hs
  exact ⟨⟨x, hx⟩, Subtype.ext hfix⟩
