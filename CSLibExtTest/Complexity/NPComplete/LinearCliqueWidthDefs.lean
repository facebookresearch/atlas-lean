/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LinearCliqueWidthDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.LinearCliqueWidth

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.CliqueWidth

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : CliqueWidthInstance) :
    linearCliqueWidthDec (bitEncode i) = true ↔ WellFormed i ∧ LinearCliqueWidthFeasible i := by
  simp [linearCliqueWidthDec, bitDecode_bitEncode]

/-- With one label no join is possible, so a linearly generated graph has no edges. -/
private theorem linearGenerated_one_no_adj {V : Type} {G : SimpleGraph V} {l : V → Fin 1}
    (h : LinearGenerated 1 V G l) : ∀ u v, ¬ G.Adj u v := by
  induction h with
  | vertex i => simp
  | addVertex i _ ih =>
    rintro (u | u) (v | v) huv
    · exact ih u v (SimpleGraph.sum_adj_inl.mp huv)
    · exact SimpleGraph.not_adj_sum_inl_inr _ _ huv
    · exact SimpleGraph.not_adj_sum_inl_inr _ _ huv.symm
    · exact (SimpleGraph.sum_adj_inr.mp huv).elim
  | join i j hij _ _ => exact absurd (Subsingleton.elim i j) hij
  | relabel i j _ ih => exact ih

/-- The labelled edge built linearly: vertex `0`, add vertex `1`, join labels `0` and `1`. -/
private theorem edge_linear : LinearGenerated 2 (Unit ⊕ Unit)
    (((⊥ : SimpleGraph Unit) ⊕g (⊥ : SimpleGraph Unit)) ⊔
      SimpleGraph.fromRel fun u v => Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1) u = 0 ∧
        Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1) v = 1)
    (Sum.elim (fun _ => 0) (fun _ => 1)) :=
  .join 0 1 (by decide) (.addVertex 1 (.vertex 0))

/-- The linear expression for the edge is also a (general) expression, through
`LinearGenerated.generated`. -/
example : Generated 2 (Unit ⊕ Unit)
    (((⊥ : SimpleGraph Unit) ⊕g (⊥ : SimpleGraph Unit)) ⊔
      SimpleGraph.fromRel fun u v => Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1) u = 0 ∧
        Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1) v = 1)
    (Sum.elim (fun _ => 0) (fun _ => 1)) :=
  edge_linear.generated

/-- The edge has linear clique-width at most `2`: it is isomorphic to the graph of
`edge_linear`. -/
private theorem edge_width_two_feasible :
    LinearCliqueWidthFeasible ((2, [(0, 1)], 2) : CliqueWidthInstance) :=
  ⟨_, _, _, edge_linear, ⟨{
    toFun := fun v => if v = 0 then .inl () else .inr ()
    invFun := Sum.elim (fun _ => 0) (fun _ => 1)
    left_inv := fun v => by fin_cases v <;> rfl
    right_inv := by rintro (⟨⟩ | ⟨⟩) <;> rfl
    map_rel_iff' := fun {a b} => by
      fin_cases a <;> fin_cases b <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph] }⟩⟩

/-- The decision problem accepts the edge with width `2`. -/
example : linearCliqueWidthDec (bitEncode ((2, [(0, 1)], 2) : CliqueWidthInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 2) : CliqueWidthInstance) := by unfold WellFormed; decide
  simp [linearCliqueWidthDec, bitDecode_bitEncode, hw, edge_width_two_feasible]

/-- An edge has linear clique-width more than `1`: one label generates only edgeless graphs. -/
private theorem edge_width_one_infeasible :
    ¬ LinearCliqueWidthFeasible ((2, [(0, 1)], 1) : CliqueWidthInstance) := by
  rintro ⟨V, H, l, hg, ⟨e⟩⟩
  have hadj : (Graph ((2, [(0, 1)], 1) : CliqueWidthInstance)).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  exact linearGenerated_one_no_adj hg _ _ (e.map_rel_iff.mpr hadj)

/-- The decision problem rejects the well-formed edge with width `1`. -/
example : WellFormed ((2, [(0, 1)], 1) : CliqueWidthInstance) ∧
    linearCliqueWidthDec (bitEncode ((2, [(0, 1)], 1) : CliqueWidthInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [linearCliqueWidthDec, bitDecode_bitEncode, edge_width_one_infeasible]

/-- Malformed: the empty graph, and a loop. -/
example : ¬ WellFormed ((0, [], 1) : CliqueWidthInstance) ∧
    ¬ WellFormed ((2, [(1, 1)], 2) : CliqueWidthInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : linearCliqueWidthDec [true] = false := by
  have h : bitDecode (α := CliqueWidthInstance) [true] = none := rfl
  simp [linearCliqueWidthDec, h]

end MetaMathlibExt.Complexity.NPComplete.LinearCliqueWidth
