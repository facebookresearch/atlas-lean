/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetPureThreeDirDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetPureThreeDir

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)
open PureKDirGraphRecognition (IsPureKDirGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TriangleFreeIndependentSetInstance) :
    independentSetPureThreeDirDec (bitEncode i) = true ↔
      WellFormed i ∧ TriangleFreeIndependentSetFeasible i := by
  simp [independentSetPureThreeDirDec, bitDecode_bitEncode]

private theorem adj_iff (i : TriangleFreeIndependentSetInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

private instance (i : TriangleFreeIndependentSetInstance) : DecidableRel (Graph i).Adj :=
  fun u v => decidable_of_iff _ (adj_iff i u v).symm

/-- A finset with no two adjacent members is independent. -/
private theorem indep_of (i : TriangleFreeIndependentSetInstance) (s : Finset (Fin i.1))
    (h : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬ (Graph i).Adj u v) :
    (Graph i).IsIndepSet (s : Set (Fin i.1)) :=
  fun u hu v hv huv => h u hu v hv huv


/-- With `K ≥ n` an independent set must be every vertex, so one edge makes the instance
infeasible. -/
private theorem not_feasible_of_adj (i : TriangleFreeIndependentSetInstance) (hK : i.1 ≤ i.2.2)
    (u v : Fin i.1) (h : (Graph i).Adj u v) : ¬ TriangleFreeIndependentSetFeasible i := by
  rintro ⟨s, hs, hind⟩
  have hc : s.card = Fintype.card (Fin i.1) :=
    le_antisymm (Finset.card_le_univ s) (by rw [Fintype.card_fin]; omega)
  have hu : s = Finset.univ := Finset.eq_univ_of_card s hc
  exact hind (by simp [hu]) (by simp [hu]) h.ne h

/-- One edge `0 - 1` with bound `K = 1`. -/
private abbrev edge : TriangleFreeIndependentSetInstance :=
  (2, [(0, 1)], 1)

/-- One edge `0 - 1` with bound `K = 2`. -/
private abbrev edgeTwo : TriangleFreeIndependentSetInstance :=
  (2, [(0, 1)], 2)

/-- The complete graph on four vertices with bound `K = 1`. -/
private abbrev k4 : TriangleFreeIndependentSetInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 1)

/-- Vertex `0` is the horizontal segment from `(0, 0)` to `(2, 0)` and vertex `1` the segment of
slope `1` from `(0, 0)` to `(1, 1)`; they meet at `(0, 0)`. -/
private theorem edge_pure : IsPureKDirGraph 3 (Graph edge) := by
  refine ⟨![0, 1, -1], ![(0, 0), (0, 0)], ![(2, 0), (1, 1)], ![0, 1], ?_, ?_, ?_⟩
  · intro v
    fin_cases v <;> norm_num
  · intro u v huv h
    fin_cases u <;> fin_cases v <;> simp_all
  · intro u v huv
    have hadj : (Graph edge).Adj u v := by fin_cases u <;> fin_cases v <;> simp_all <;> decide
    simp only [hadj, true_iff]
    refine ⟨(0, 0), ?_, ?_⟩ <;> refine ⟨0, le_rfl, zero_le_one, ?_, ?_⟩ <;> fin_cases u <;>
      fin_cases v <;> simp

/-- With three slopes, two of the four vertices of the complete graph share a slope, so their
segments are disjoint, but the vertices are adjacent. -/
private theorem k4_not_pure : ¬ IsPureKDirGraph 3 (Graph k4) := by
  rintro ⟨s, a, b, c, -, hpar, hadj⟩
  obtain ⟨u, v, huv, hc⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
  have hall : ∀ u v : Fin 4, u ≠ v → (Graph k4).Adj u v := by decide
  have h := (hadj u v huv).1 (hall u v huv)
  rw [hpar u v huv (by rw [hc])] at h
  exact Set.not_nonempty_empty h

/-- The decision problem accepts one edge with `K = 1`. -/
example : independentSetPureThreeDirDec (bitEncode edge) = true := by
  have hw : WellFormed edge := ⟨by decide, edge_pure, by decide, by decide⟩
  have hf : TriangleFreeIndependentSetFeasible edge := ⟨{0}, by decide, indep_of _ _ (by decide)⟩
  simp [independentSetPureThreeDirDec, bitDecode_bitEncode, hw, hf]

/-- One edge with `K = 2` is well formed but its two vertices are adjacent: rejected. -/
example : independentSetPureThreeDirDec (bitEncode edgeTwo) = false := by
  have hw : WellFormed edgeTwo := ⟨by decide, edge_pure, by decide, by decide⟩
  have hf := not_feasible_of_adj edgeTwo (by decide) 0 1 (by decide)
  simp [independentSetPureThreeDirDec, bitDecode_bitEncode, hw, hf]

/-- The complete graph on four vertices has the independent set `{0}`, but it is not PURE-3-DIR:
rejected. -/
example : TriangleFreeIndependentSetFeasible k4 ∧
    independentSetPureThreeDirDec (bitEncode k4) = false := by
  have hw : ¬ WellFormed k4 := fun h => k4_not_pure h.2.1
  exact ⟨⟨{0}, by decide, indep_of _ _ (by decide)⟩,
    by simp [independentSetPureThreeDirDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : independentSetPureThreeDirDec [true] = false := by
  have h : bitDecode (α := TriangleFreeIndependentSetInstance) [true] = none := rfl
  simp [independentSetPureThreeDirDec, h]

end MetaMathlibExt.Complexity.NPComplete.IndependentSetPureThreeDir
