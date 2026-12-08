/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PolarGraphRecognitionDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PolarGraphRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PolarityTriangleFree (IsPolar)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PolarGraphRecognitionInstance) :
    polarGraphRecognitionDec (bitEncode i) = true ↔
      WellFormed i ∧ PolarGraphRecognitionFeasible i := by
  simp [polarGraphRecognitionDec, bitDecode_bitEncode]

/-- A graph in which any two distinct vertices are adjacent is polar: the empty part is complete
multipartite, and the whole graph is a single clique. -/
private theorem isPolar_of_adj {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ u v, u ≠ v → G.Adj u v) : IsPolar G :=
  ⟨∅, ⟨fun ⟨_, ha⟩ => False.elim (ha : False)⟩,
    fun u v huv _ => h u.1 v.1 fun e => huv (Subtype.ext e)⟩

/-- A graph is not polar when, for every part given by its indicator `s`, either the part
contains an induced `K₁ ∪ K₂` (`v - w` and `u` adjacent to neither), so it is not complete
multipartite, or the rest contains an induced path `u - v - w`, so it is not a cluster graph. -/
private theorem not_isPolar {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ s : Fin n → Bool,
      (∃ u v w, s u = true ∧ s v = true ∧ s w = true ∧ G.Adj v w ∧ ¬ G.Adj u v ∧
        ¬ G.Adj u w) ∨
      (∃ u v w, s u = false ∧ s v = false ∧ s w = false ∧ u ≠ w ∧ G.Adj u v ∧ G.Adj v w ∧
        ¬ G.Adj u w)) :
    ¬ IsPolar G := by
  classical
  rintro ⟨A, hA, hc⟩
  rcases h (fun x => decide (x ∈ A)) with
    ⟨u, v, w, hu, hv, hw, hvw, hnuv, hnuw⟩ | ⟨u, v, w, hu, hv, hw, huw, huv, hvw, hnuw⟩
  · simp only [decide_eq_true_eq] at hu hv hw
    exact @IsTrans.trans _ _ hA ⟨v, hv⟩ ⟨u, hu⟩ ⟨w, hw⟩ (fun h => hnuv h.symm) hnuw hvw
  · simp only [decide_eq_false_iff_not] at hu hv hw
    have hr : (G.induce Aᶜ).Reachable ⟨u, hu⟩ ⟨w, hw⟩ :=
      (show (G.induce Aᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv).reachable.trans
        (show (G.induce Aᶜ).Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw).reachable
    exact hnuw (hc ⟨u, hu⟩ ⟨w, hw⟩ (fun e => huw (congrArg Subtype.val e)) hr)

/-- The single edge `0 - 1`. -/
private abbrev edge : PolarGraphRecognitionInstance := (2, [(0, 1)])

/-- A graph on seven vertices that is not polar. -/
private abbrev seven : PolarGraphRecognitionInstance :=
  (7, [(0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4)])

/-- The edge is a clique, hence polar; the decision problem accepts it. -/
example : polarGraphRecognitionDec (bitEncode edge) = true := by
  have hw : WellFormed edge := by unfold WellFormed; decide
  have hf : PolarGraphRecognitionFeasible edge := isPolar_of_adj _ fun u v h => by
    fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  simp [polarGraphRecognitionDec, bitDecode_bitEncode, hw, hf]

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 100000 in
/-- The seven-vertex graph is not polar: for every vertex subset, either it is not complete
multipartite or its complement is not a cluster graph (checked over all `128` subsets). -/
private theorem seven_infeasible : ¬ PolarGraphRecognitionFeasible seven := by
  apply not_isPolar
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  decide

/-- The decision problem rejects the well-formed seven-vertex graph. -/
example : WellFormed seven ∧ polarGraphRecognitionDec (bitEncode seven) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [polarGraphRecognitionDec, bitDecode_bitEncode, seven_infeasible]⟩

/-- Malformed: a self-loop. The graph drops it, leaving one vertex, which is polar, so the
feasibility predicate accepts the instance; `WellFormed` rejects it. -/
example : PolarGraphRecognitionFeasible ((1, [(0, 0)]) : PolarGraphRecognitionInstance) ∧
    polarGraphRecognitionDec (bitEncode ((1, [(0, 0)]) : PolarGraphRecognitionInstance)) =
      false := by
  have hw : ¬ WellFormed ((1, [(0, 0)]) : PolarGraphRecognitionInstance) := by
    unfold WellFormed; decide
  exact ⟨isPolar_of_adj _ fun u v h => absurd (Subsingleton.elim u v) h,
    by simp [polarGraphRecognitionDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : polarGraphRecognitionDec [true] = false := by
  have h : bitDecode (α := PolarGraphRecognitionInstance) [true] = none := rfl
  simp [polarGraphRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.PolarGraphRecognition
