/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.EvenUnicyclicEdgeProjector
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A square with a pendant edge

Apply the graph theorem to the walk `0, 1, 2, 3, 0`. Then, independently, check the four
Penrose equations on an explicit rational matrix with columns in order `01, 12, 23, 30, 04`.
-/

open Matrix SimpleGraph Sym2

namespace CycleProjector.Five

private def E : Finset (Sym2 (Fin 5)) := {s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(0, 4)}

private def G : SimpleGraph (Fin 5) := fromEdgeSet (E : Set (Sym2 (Fin 5)))

private instance : DecidableRel G.Adj := fun a b ↦
  inferInstanceAs (Decidable (s(a, b) ∈ E ∧ a ≠ b))

private def C : G.Walk 0 0 :=
  .cons (show G.Adj 0 1 by decide) (.cons (show G.Adj 1 2 by decide)
    (.cons (show G.Adj 2 3 by decide) (.cons (show G.Adj 3 0 by decide) .nil)))

example : C.support = [0, 1, 2, 3, 0] := rfl

private theorem connected : G.Connected := by
  refine G.connected_iff_exists_forall_reachable.mpr ⟨0, fun w ↦ ?_⟩
  fin_cases w
  · exact ⟨.nil⟩
  · exact (show G.Adj 0 1 by decide).reachable
  · exact (show G.Adj 0 1 by decide).reachable.trans (show G.Adj 1 2 by decide).reachable
  · exact (show G.Adj 0 3 by decide).reachable
  · exact (show G.Adj 0 4 by decide).reachable

private theorem card_edgeSet : Fintype.card G.edgeSet = 5 := by
  have h : G.edgeFinset = E := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeFinset, mem_edgeSet]
      fin_cases a <;> fin_cases b <;> decide
  rw [G.card_edgeSet, h]
  decide

private theorem isCycle : C.IsCycle := by
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  rw [Walk.isPath_def]
  exact ⟨by decide, by decide⟩

private theorem unique_edges {w : Fin 5} (q : G.Walk w w) (hq : q.IsCycle) :
    q.edges.toFinset = C.edges.toFinset :=
  (Unicyclic.unique_cycle_edges_iff_card connected isCycle).2 (by simpa using card_edgeSet) q hq

-- Deleting a square edge leaves a connected graph with four edges and five vertices.
example : (G.deleteEdges {s(0, 1)}).IsTree := by
  have he : s(0, 1) ∈ C.edges := by decide
  apply isTree_iff_connected_and_card.mpr
  refine ⟨connected.preconnected.connected_deleteEdges_of_not_isBridge
    (fun hb ↦ hb.notMem_edges_of_isCycle isCycle he), ?_⟩
  rw [Nat.card_coe_set_eq, edgeSet_deleteEdges,
    Set.ncard_sdiff_singleton_add_one (C.edges_subset_edgeSet he), ← Set.fintypeCard_eq_ncard,
    Nat.card_eq_fintype_card, Fintype.card_fin, card_edgeSet]

private def edge (i j : Fin 5) (h : G.Adj i j := by decide) : G.edgeSet := ⟨s(i, j), h⟩

private abbrev M : Matrix (Fin 5) G.edgeSet ℝ := (G.incMatrix ℝ).submatrix id Subtype.val

private noncomputable abbrev P := M.moorePenrose * M

private noncomputable abbrev z := C.alternatingEdgeSign

private theorem signs : z (edge 0 1) = 1 ∧ z (edge 1 2) = -1 ∧ z (edge 2 3) = 1 ∧
    z (edge 3 0) = -1 ∧ z (edge 0 4) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (-1 : ℝ) ^ 0 = 1
    norm_num
  · change (-1 : ℝ) ^ 1 = -1
    norm_num
  · change (-1 : ℝ) ^ 2 = 1
    norm_num
  · change (-1 : ℝ) ^ 3 = -1
    norm_num
  · rfl

-- Extract both off-diagonal signs, both diagonal cases, and an actual bridge.
example : P (edge 0 1) (edge 1 2) = 1 / 4 ∧ P (edge 0 1) (edge 2 3) = -(1 / 4) ∧
    P (edge 0 1) (edge 0 1) = 3 / 4 ∧ P (edge 0 4) (edge 0 4) = 1 ∧ G.IsBridge s(0, 4) := by
  have h := Unicyclic.edge_projector connected C isCycle ⟨2, rfl⟩ unique_edges
  have hP : P = 1 - (4 : ℝ)⁻¹ • vecMulVec z z := h.1
  have hs := h.2 (edge 0 1)
  have hl := h.2 (edge 0 4)
  have hd : P (edge 0 4) (edge 0 4) = 1 := hl.1
  refine ⟨?_, ?_, ?_, hd, hl.2.mp hd⟩
  · rw [hP]
    norm_num [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, vecMulVec_apply,
      signs.1, signs.2.1, show edge 0 1 ≠ edge 1 2 by decide]
  · rw [hP]
    norm_num [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, vecMulVec_apply,
      signs.1, signs.2.2.1, show edge 0 1 ≠ edge 2 3 by decide]
  · calc
      _ = 1 - (4 : ℝ)⁻¹ := hs.1
      _ = _ := by norm_num

-- Positive signs on every square edge cannot give an incidence null vector.
private theorem unsigned_not_kernel :
    M *ᵥ (fun e ↦ if e.val ∈ C.edges then (1 : ℝ) else 0) ≠ 0 := by
  intro h
  have hrow := congrFun h 1
  let f (e : G.edgeSet) : ℝ := M 1 e * (if e.val ∈ C.edges then 1 else 0)
  change ∑ e, f e = 0 at hrow
  have hterm (e : G.edgeSet) : 0 ≤ f e := by
    change 0 ≤ G.incMatrix ℝ 1 e.val * _
    simp only [incMatrix_apply']
    split_ifs <;> norm_num
  have hone : f (edge 0 1) = 1 := by
    change G.incMatrix ℝ 1 s(0, 1) * _ = 1
    rw [incMatrix_apply', ite_eq_left (by decide), ite_eq_left (by decide), mul_one]
  have hle := Finset.single_le_sum (f := f) (fun e _ ↦ hterm e) (Finset.mem_univ (edge 0 1))
  linarith

/-! ## Independent rational calculation -/

private abbrev Mat (R : Type*) := Matrix (Fin 5) (Fin 5) R

private def incidenceQ : Mat ℚ :=
  !![1, 0, 0, 1, 1;
     1, 1, 0, 0, 0;
     0, 1, 1, 0, 0;
     0, 0, 1, 1, 0;
     0, 0, 0, 0, 1]

private noncomputable def B := incidenceQ.map (Rat.castHom ℝ)

private def columnEdge : Fin 5 → G.edgeSet :=
  ![edge 0 1, edge 1 2, edge 2 3, edge 3 0, edge 0 4]

example : Function.Bijective columnEdge := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by rw [Fintype.card_fin, card_edgeSet]⟩
  change ∀ i j, columnEdge i = columnEdge j → i = j
  decide +kernel

-- The displayed matrix really is the graph's incidence matrix in this edge order.
example : M.submatrix id columnEdge = B := by
  ext i j
  change G.incMatrix ℝ i (columnEdge j).val = B i j
  rw [incMatrix_apply']
  fin_cases i <;> fin_cases j
  all_goals first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]
  all_goals norm_num [B, incidenceQ]

private def inverseQ : Mat ℚ := (1 / 20 : ℚ) •
  !![6,  9, -4, -1, -6;
    -2,  7,  8, -3,  2;
    -2, -3,  8,  7,  2;
     6, -1, -4,  9, -6;
     4, -4,  4, -4, 16]

private def projectorQ : Mat ℚ := (1 / 4 : ℚ) •
  !![ 3,  1, -1,  1, 0;
      1,  3,  1, -1, 0;
     -1,  1,  3,  1, 0;
      1, -1,  1,  3, 0;
      0,  0,  0,  0, 4]

private theorem penrose : IsMoorePenroseInverse B (inverseQ.map (Rat.castHom ℝ)) := by
  have h₁ : incidenceQ * inverseQ * incidenceQ = incidenceQ := by decide +kernel
  have h₂ : inverseQ * incidenceQ * inverseQ = inverseQ := by decide +kernel
  have h₃ : (incidenceQ * inverseQ)ᵀ = incidenceQ * inverseQ := by decide +kernel
  have h₄ : (inverseQ * incidenceQ)ᵀ = inverseQ * incidenceQ := by decide +kernel
  let lift := fun (A : Mat ℚ) ↦ A.map (Rat.castHom ℝ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [lift, Matrix.map_mul, B] using congrArg lift h₁
  · simpa only [lift, Matrix.map_mul, B] using congrArg lift h₂
  · simpa only [lift, Matrix.map_mul, B, Matrix.transpose_map] using congrArg lift h₃
  · simpa only [lift, Matrix.map_mul, B, Matrix.transpose_map] using congrArg lift h₄

private theorem numerical_projector : B.moorePenrose * B = projectorQ.map (Rat.castHom ℝ) := by
  have h : inverseQ * incidenceQ = projectorQ := by decide +kernel
  rw [← penrose.eq_moorePenrose, B, ← Matrix.map_mul, h]

-- The ordinary inverse loses even the bridge diagonal.
private theorem inverse_mul_incidence_zero : B⁻¹ * B = 0 ∧ B.moorePenrose * B ≠ 0 := by
  have hdiag := congrArg (fun A : Mat ℝ ↦ A 0 0) numerical_projector
  have hbridge := congrArg (fun A : Mat ℝ ↦ A 4 4) numerical_projector
  constructor
  · have hdet : ¬ IsUnit B.det := by
      intro hu
      rw [moorePenrose_eq_inv_of_isUnit ((Matrix.isUnit_iff_isUnit_det B).mpr hu),
        Matrix.nonsing_inv_mul B hu] at hdiag
      norm_num [projectorQ, Matrix.smul_apply] at hdiag
    rw [Matrix.nonsing_inv_apply_not_isUnit B hdet, Matrix.zero_mul]
  · intro h
    rw [h] at hbridge
    norm_num [projectorQ, Matrix.smul_apply] at hbridge

end CycleProjector.Five
