/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.GraphTheory.PathSizeRamseySubquadratic

/-! # Colour-class regression for the two-vertex path -/

namespace MathlibExtTest.GraphTheory.PathSizeRamseySubquadratic

open SimpleGraph
open MathlibExt.GraphTheory.PathSizeRamseyLinearOWR1386Problem007Wanted (colourClass)

private def host : SimpleGraph (Fin 3) := edge 0 1

private theorem class_adj_iff (b k : Bool) {x y : Fin 3} :
    (colourClass host (fun _ ↦ b) k).Adj x y ↔ host.Adj x y ∧ b = k := by
  simp only [colourClass, fromEdgeSet_adj, Set.mem_setOf_eq, mem_edgeSet]
  exact ⟨And.left, fun h ↦ ⟨h, host.ne_of_adj h.1⟩⟩

private theorem path_in_active_class (b : Bool) :
    (pathGraph 2).IsContained (colourClass host (fun _ ↦ b) b) := by
  let f := Fin.castLEEmb (by decide : 2 ≤ 3)
  refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
  intro x y h
  apply (class_adj_iff b b).mpr
  refine ⟨?_, rfl⟩
  have hxy : x.val + 1 = y.val ∨ y.val + 1 = x.val := pathGraph_adj.mp h
  change (edge (0 : Fin 3) 1).Adj (f x) (f y)
  rw [edge_adj]
  fin_cases x <;> fin_cases y <;> norm_num [f, Fin.castLEEmb, Fin.castLE] at hxy ⊢

private theorem no_path_in_inactive_class (b : Bool) :
    ¬(pathGraph 2).IsContained (colourClass host (fun _ ↦ b) (!b)) := by
  rintro ⟨f⟩
  have h := f.toHom.map_adj (pathGraph_adj.mpr (Or.inl rfl) : (pathGraph 2).Adj 0 1)
  have hb := ((class_adj_iff b (!b)).mp h).2
  cases b <;> simp at hb

-- Swapping the colours swaps exactly which class contains the two-vertex path.
example : (pathGraph 2).IsContained (colourClass host (fun _ ↦ false) false) ∧
    ¬(pathGraph 2).IsContained (colourClass host (fun _ ↦ false) true) ∧
    (pathGraph 2).IsContained (colourClass host (fun _ ↦ true) true) ∧
    ¬(pathGraph 2).IsContained (colourClass host (fun _ ↦ true) false) :=
  ⟨path_in_active_class false, no_path_in_inactive_class false,
    path_in_active_class true, no_path_in_inactive_class true⟩

-- Vertex 2 stays isolated in both classes, including the class assigned to every pair.
example (b k : Bool) (v : Fin 3) : ¬(colourClass host (fun _ ↦ b) k).Adj 2 v := by
  intro h
  have hHost := ((class_adj_iff b k).mp h).1
  have hEnds := (edge_adj (s := (0 : Fin 3)) (t := 1) 2 v).mp hHost
  rcases hEnds.1 with ⟨h₂, _⟩ | ⟨h₂, _⟩
  · exact (by decide : (2 : Fin 3) ≠ 0) h₂
  · exact (by decide : (2 : Fin 3) ≠ 1) h₂

end MathlibExtTest.GraphTheory.PathSizeRamseySubquadratic
