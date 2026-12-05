/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityMonopolarDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityMonopolar

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open GraphColoring (GraphColoringInstance Graph GraphColoringFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ThreeColorabilityMonopolarInstance) :
    threeColorabilityMonopolarDec (bitEncode i) = true ↔
      WellFormed i ∧ ThreeColorabilityMonopolarFeasible i := by
  simp [threeColorabilityMonopolarDec, bitDecode_bitEncode]

/-- A graph in which any two distinct vertices are adjacent is monopolar: take the empty stable
set. -/
private theorem isMonopolar_of_adj {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ u v, u ≠ v → G.Adj u v) : IsMonopolar G :=
  ⟨∅, by simp, fun u v huv _ => h u.1 v.1 fun e => huv (Subtype.ext e)⟩

/-- A graph is not monopolar when the complement of every independent set, given by its
indicator `s`, contains an induced path `u - v - w`. -/
private theorem not_isMonopolar {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ s : Fin n → Bool, (∀ u v, s u = true → s v = true → ¬ G.Adj u v) →
      ∃ u v w, s u = false ∧ s v = false ∧ s w = false ∧ u ≠ w ∧ G.Adj u v ∧ G.Adj v w ∧
        ¬ G.Adj u w) :
    ¬ IsMonopolar G := by
  classical
  rintro ⟨A, hA, hc⟩
  obtain ⟨u, v, w, hu, hv, hw, huw, huv, hvw, hnuw⟩ := h (fun x => decide (x ∈ A))
    (fun u v hu hv hadj => hA (by simpa using hu) (by simpa using hv) hadj.ne hadj)
  simp only [decide_eq_false_iff_not] at hu hv hw
  have hr : (G.induce Aᶜ).Reachable ⟨u, hu⟩ ⟨w, hw⟩ :=
    (show (G.induce Aᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv).reachable.trans
      (show (G.induce Aᶜ).Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw).reachable
  exact hnuw (hc ⟨u, hu⟩ ⟨w, hw⟩ (fun e => huw (congrArg Subtype.val e)) hr)

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : ThreeColorabilityMonopolarInstance := (3, [(0, 1), (1, 2), (0, 2)])

/-- The complete graph `K₄`. -/
private abbrev k4 : ThreeColorabilityMonopolarInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])

/-- The wheel `W₄`: the square `1 - 3 - 2 - 4 - 1` and a hub `0` joined to all four. -/
private abbrev wheel : ThreeColorabilityMonopolarInstance :=
  (5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4)])

/-- The GRAPH COLORING instance fixes the bound at `3`. -/
example : withThreeColors triangle = (3, [(0, 1), (1, 2), (0, 2)], 3) := rfl

/-- The triangle is a clique, hence monopolar, and it is `3`-colourable; the decision problem
accepts it. -/
example : threeColorabilityMonopolarDec (bitEncode triangle) = true := by
  have hadj : ∀ u v : Fin 3, u ≠ v → (Graph (withThreeColors triangle)).Adj u v :=
    fun u v h => by
      fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hw : WellFormed triangle :=
    ⟨by unfold GraphColoring.WellFormed; decide, isMonopolar_of_adj _ hadj⟩
  have hf : ThreeColorabilityMonopolarFeasible triangle :=
    (Graph (withThreeColors triangle)).colorable_of_fintype
  simp [threeColorabilityMonopolarDec, bitDecode_bitEncode, hw, hf]

/-- `K₄` is monopolar: the stable set `{0}` leaves the clique on `1, 2, 3`. -/
private theorem k4_monopolar : IsMonopolar (Graph (withThreeColors k4)) := by
  have hadj : ∀ u v : Fin 4, u ≠ v → (Graph (withThreeColors k4)).Adj u v := fun u v h => by
    fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨{0}, ?_, fun u v huv _ => hadj u.1 v.1 fun e => huv (Subtype.ext e)⟩
  intro u hu v hv huv
  simp only [Set.mem_singleton_iff] at hu hv
  exact absurd (hu.trans hv.symm) huv

/-- `K₄` is not `3`-colourable. -/
private theorem k4_infeasible : ¬ ThreeColorabilityMonopolarFeasible k4 := by
  intro h
  have hadj : ∀ u v : Fin 4, u ≠ v → (Graph (withThreeColors k4)).Adj u v := fun u v h => by
    fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  exact h.cliqueFree (by decide : 3 < 4) Finset.univ
    ⟨fun x _ y _ hxy => hadj x y hxy, by simp⟩

/-- The decision problem rejects the well-formed `K₄`. -/
example : WellFormed k4 ∧ threeColorabilityMonopolarDec (bitEncode k4) = false :=
  ⟨⟨by unfold GraphColoring.WellFormed; decide, k4_monopolar⟩,
    by simp [threeColorabilityMonopolarDec, bitDecode_bitEncode, k4_infeasible]⟩

set_option synthInstance.maxSize 4096 in
/-- Malformed: the wheel is not monopolar (checked over all `32` vertex subsets), but it is
`3`-colourable (hub `0`, the pairs `{1, 2}` and `{3, 4}`), so the feasibility predicate accepts
it; the decision problem rejects it. -/
example : ThreeColorabilityMonopolarFeasible wheel ∧
    threeColorabilityMonopolarDec (bitEncode wheel) = false := by
  have hm : ¬ IsMonopolar (Graph (withThreeColors wheel)) := by
    apply not_isMonopolar
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  have hw : ¬ WellFormed wheel := fun h => hm h.2
  have hc : ThreeColorabilityMonopolarFeasible wheel :=
    ⟨SimpleGraph.Coloring.mk (![0, 1, 1, 2, 2] : Fin 5 → Fin 3) fun {u v} h => by
      revert h
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      revert u v
      decide⟩
  exact ⟨hc, by simp [threeColorabilityMonopolarDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : threeColorabilityMonopolarDec [true] = false := by
  have h : bitDecode (α := ThreeColorabilityMonopolarInstance) [true] = none := rfl
  simp [threeColorabilityMonopolarDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityMonopolar
