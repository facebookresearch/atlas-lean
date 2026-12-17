/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.BenzenoidsFullerenes.FullereneModels

/-!
# Tests for cubic polyhedra and fullerene graphs

Every face of a fullerene graph is counted once among its pentagons and hexagons, no graph on at
most three vertices is a fullerene graph, and there is no fullerene graph with at most three
vertices.
-/

namespace DomainsTest.Chemistry.BenzenoidsFullerenes.FullereneModels

open Domains.Chemistry.BenzenoidsFullerenes

/-- The faces of a fullerene graph are its pentagons and its hexagons. -/
theorem pentagonCount_add_hexagonCount {V : Type*} (F : FullereneGraph V) :
    F.pentagonCount + F.hexagonCount = F.faces.card := by
  unfold CubicPolyhedron.pentagonCount CubicPolyhedron.hexagonCount
  have h : F.faces.filter (fun f => f.card = 6) = F.faces.filter (fun f => ¬ f.card = 5) := by
    apply Finset.filter_congr
    intro f hf
    rcases F.face_card f hf with h5 | h6 <;> omega
  rw [h, Finset.card_filter_add_card_filter_not]

/-- A graph on fewer than four vertices is not a fullerene graph. -/
theorem not_isFullereneGraph_of_lt {n : ℕ} (hn : n < 4) (G : SimpleGraph (Fin n)) :
    ¬ IsFullereneGraph G := by
  rintro ⟨F, -⟩
  have h := F.four_le_card
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  omega

/-- There is no fullerene graph with at most three vertices. -/
theorem fullereneCountUpTo_three : fullereneCountUpTo 3 = 0 := by
  unfold fullereneCountUpTo
  refine Finset.sum_eq_zero fun m hm => ?_
  have hm4 : m < 4 := Finset.mem_range.mp hm
  have : IsEmpty (FullereneIsoClass m) :=
    ⟨fun q => Quot.ind (β := fun _ => False)
      (fun G => not_isFullereneGraph_of_lt hm4 G.1 G.2) q⟩
  exact Nat.card_of_isEmpty

end DomainsTest.Chemistry.BenzenoidsFullerenes.FullereneModels
