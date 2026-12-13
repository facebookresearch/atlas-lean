/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.NaplesMarkedPolygonDissections
import Mathlib.Tactic.NormNum

/-! # Tests of marked inner polygons -/

open MetaMathlibExt Finset

-- In the hexagon a quadrilateral can have two separate triangular ears.
example : IsInnerPolygonDissection 6 4 {(0, 2), (3, 5)} {0, 2, 3, 5} ∧
    (0, 5) ∈ inscribedPolygonEdges ({0, 2, 3, 5} : Finset (Fin 6)) ∧
    (0, 3) ∉ inscribedPolygonEdges ({0, 2, 3, 5} : Finset (Fin 6)) := by
  decide

-- Both outside triangles may also lie beyond the same edge. The chord (2,5) is not
-- then an edge of the quadrilateral, whereas the closing chord (0,3) is.
example : IsInnerPolygonDissection 6 4 {(0, 3), (3, 5)} {0, 1, 2, 3} ∧
    (0, 3) ∈ inscribedPolygonEdges ({0, 1, 2, 3} : Finset (Fin 6)) ∧
    (2, 5) ∉ inscribedPolygonEdges ({0, 1, 2, 3} : Finset (Fin 6)) := by
  decide

-- An inner polygon cannot have more vertices than the outer polygon.
example : ¬ IsInnerPolygonDissection 5 6 ∅ univ := by decide

-- The five labeled pentagon dissections give twenty marked objects, not five.
open Classical in
example : (univ.filter fun x : Finset (Fin 5 × Fin 5) × Finset (Fin 5) × (Fin 5 × Fin 5) =>
    IsInnerPolygonDissection 5 4 x.1 x.2.1 ∧ x.2.2 ∈ inscribedPolygonEdges x.2.1).card = 20 := by
  rw [← mul_descendingStrictNaplesCount_eq_card_dissection (n := 3) (k := 1) (by decide)]
  have h := (descendingNaplesCount_eq_choose (n := 3) (k := 1) (by decide) (by decide)).2
  norm_num [Nat.choose] at h
  have hc : descendingStrictNaplesCount 3 1 = 4 := by exact_mod_cast h
  norm_num [hc]
