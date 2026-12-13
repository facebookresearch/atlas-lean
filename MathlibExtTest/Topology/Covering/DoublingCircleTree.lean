/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.DoublingCircleTree

noncomputable section
open Set Topology DoublingCircle
namespace DoublingCircleTreeTest

example : coordinates a = trans 1 ∧ coordinates b = rise 1 := generators
example : unit (-1) ≠ 0 := by
  intro h
  have eq := rat_unit (-1)
  rw [h, Dyadic.toRat_zero] at eq
  norm_num at eq

-- At level zero, 0 and 1 represent the same integer coset; at level one they split.
example : vertex 0 0 = vertex 1 0 :=
  (vertex_eq ..).mpr ⟨rfl, 1, by simp [form, unit_zero]⟩
example : vertex 0 1 ≠ vertex 1 1 := by simpa only [zero_add, unit_zero] using children_ne 0 0
example (p : Dyadic) (j : ℤ) : incidence.Adj (vertex p j) (vertex (p + unit j) (j + 1)) :=
  (neighbors ..).mpr (.inr (.inr rfl))
example : incidence.IsTree := incidence_tree
example (p : Dyadic) (j : ℤ) : Nat.card (incidence.neighborSet (vertex p j)) = 3 := trivalent p j
example : IsQuotientMap edgeAssembly := edge_quotient
example (p : Dyadic) (j : ℤ) : segment (vertex p (j + 1)) 0 = (vertex p j).val ∧
    segment (vertex p (j + 1)) 1 = (vertex p (j + 1)).val := ends p j
example : ContractibleSpace Tree := treeContractible

-- The two bottom representatives have the same seam point, not two different seams.
example (z : UnitAddCircle) : cylinder (0, z) = cylinder (1, 2 • z) := seam z
example (q : Dyadic) (j : ℤ) (t : unitInterval) (x : ℝ) :
    projection (along q ((j : ℝ) + t.val), x) = cylinder (t, phase q (j + 1) x) := strip ..
example : IsQuotientCoveringMap projection Aff := universal.1
example : SimplyConnectedSpace Up := universal.2.2.2
example (p : Dyadic) (h x : ℝ) : deckGroup a • (along p h, x) = (along (1 + p) h, 1 + x) :=
  core_action ..
example (p : Dyadic) (h x : ℝ) : deckGroup b • (along p h, x) = (along (2 * p) (1 + h), 2 * x) :=
  stable_action ..
example (y : Base) : FundamentalGroup Base y ≃* MetaMathlibExt.BaumslagSolitar 1 2 := fundamental y
example (t : unitInterval) : fibreLoop t = cylinder (1, (t.val : UnitAddCircle)) := fibre_at t
example (t : unitInterval) : stableLoop t = cylinder (unitInterval.symm t, 0) := stable_at t
example : groupAt baseLift (FundamentalGroup.fromPath (.mk fibreLoop)) = a ∧
    groupAt baseLift (FundamentalGroup.fromPath (.mk stableLoop)) = b := marked_generators
example :
    let A := FundamentalGroup.fromPath (.mk fibreLoop)
    let B := FundamentalGroup.fromPath (.mk stableLoop)
    B * A * B⁻¹ = A ^ 2 := marked_relation

end DoublingCircleTreeTest
