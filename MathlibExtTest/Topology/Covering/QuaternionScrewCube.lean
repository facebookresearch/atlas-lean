/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.QuaternionScrewCube

noncomputable section
open Set Function Topology QuaternionScrew QuaternionGroup
namespace QuaternionScrewTest

example : Space ≃ₜ MulAction.orbitRel.Quotient (QuaternionGroup 2) S3 := chamberHomeo
example : Quot UnitScrew ≃ₜ Space := unitCubeQuotient
example : IsQuotientMap point := pointQ
example (p : Cube) (h : (p 0).val = -1) : point (turn 0 p) = point p ∧ (turn 0 p 0).val = 1 :=
  right_screw 0 p h
example (p : Cube) : (turn 0 p 1).val = -(p 2).val ∧ (turn 0 p 2).val = (p 1).val :=
  ⟨(face_formulas p).1, (face_formulas p).2.1⟩
example (p q : Cube) : point p = point q ↔ p = q ∨ Screw p q ∨ Screw q p := point_rel p q
example (p : Cube) : projection (radialHomeo (chamber p)) = point p := at_cube p
example (p : Cube) :
    (radialHomeo (chamber p)).val =
      let q : Quaternion ℝ := ⟨1, (p 0).val, (p 1).val, (p 2).val⟩
      ‖q‖⁻¹ • q := chamber_quaternion p
example (g : QuaternionGroup 2) (v : S3) : (g • v).val = unitQ g * v.val := sphere_action g v
example : IsQuotientCoveringMap projection (QuaternionGroup 2) ∧ SimplyConnectedSpace S3 :=
  universal
example (p : Space) : Nat.card (projection ⁻¹' {p}) = 8 := sheets p
example (p : Space) : FundamentalGroup Space p ≃* QuaternionGroup 2 := fundamental p
example : markGroup (FundamentalGroup.fromPath (.mk (edgeLoop 1))) = xa 2 := edge_labels.1
example : markGroup (FundamentalGroup.fromPath (.mk (edgeLoop 2))) = a 1 := edge_labels.2
example (i : Fin 3) (t : unitInterval) : edgeLoop i t ∈ Cells.skeleton 1 :=
  Cells.loops_in_skeleton i t
example (p : Cube) : point p ∈ Cells.skeleton 1 ↔ Cells.dimension p ≤ 1 := Cells.skeleton_iff 1 p

-- Cell counts concern the constructed CW structure on the whole topological quotient.
local instance : CWComplex (univ : Set Space) := Cells.decomposition

example : Nat.card (RelCWComplex.cell (univ : Set Space) 0) = 2 := Cells.cell_counts.1
example : Nat.card (RelCWComplex.cell (univ : Set Space) 1) = 4 := Cells.cell_counts.2.1
example : Nat.card (RelCWComplex.cell (univ : Set Space) 2) = 3 := Cells.cell_counts.2.2.1
example : Nat.card (RelCWComplex.cell (univ : Set Space) 3) = 1 := Cells.cell_counts.2.2.2.1
example (n : ℕ) : IsEmpty (RelCWComplex.cell (univ : Set Space) (n + 4)) :=
  Cells.cell_counts.2.2.2.2 n
example (i : Fin 4) : ∃ c : RelCWComplex.cell (univ : Set Space) 1,
    Cells.edgeRegion i = RelCWComplex.openCell (C := univ) 1 c := Cells.edgeRegion_cell i
example (t : unitInterval) (ht : 0 < t ∧ t < 1) : Cells.rim 1 2 t ∈ Cells.edgeRegion 2 := by
  have h := Cells.face_edges 1 2 t ht.1 ht.2
  rw [Cells.edge_order] at h
  exact h

end QuaternionScrewTest
