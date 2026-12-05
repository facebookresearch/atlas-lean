/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MonopolarityTriangleFreePlanarSubcubicDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MonopolarityTriangleFreePlanarSubcubic

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MonopolarityInstance) :
    monopolarityTriangleFreePlanarSubcubicDec (bitEncode i) = true ↔
      WellFormed i ∧ MonopolarityFeasible i := by
  simp [monopolarityTriangleFreePlanarSubcubicDec, bitDecode_bitEncode]

/-- A graph in which any two distinct vertices are adjacent is monopolar: take the empty stable
set. -/
private theorem isMonopolar_of_adj {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ u v, u ≠ v → G.Adj u v) : PartitionIntoCliquesMonopolar.IsMonopolar G :=
  ⟨∅, by simp, fun u v huv _ => h u.1 v.1 fun e => huv (Subtype.ext e)⟩

/-- A graph is not monopolar when the complement of every independent set, given by its
indicator `s`, contains an induced path `u - v - w`. -/
private theorem not_isMonopolar {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ s : Fin n → Bool, (∀ u v, s u = true → s v = true → ¬ G.Adj u v) →
      ∃ u v w, s u = false ∧ s v = false ∧ s w = false ∧ u ≠ w ∧ G.Adj u v ∧ G.Adj v w ∧
        ¬ G.Adj u w) :
    ¬ PartitionIntoCliquesMonopolar.IsMonopolar G := by
  classical
  rintro ⟨A, hA, hc⟩
  obtain ⟨u, v, w, hu, hv, hw, huw, huv, hvw, hnuw⟩ := h (fun x => decide (x ∈ A))
    (fun u v hu hv hadj => hA (by simpa using hu) (by simpa using hv) hadj.ne hadj)
  simp only [decide_eq_false_iff_not] at hu hv hw
  have hr : (G.induce Aᶜ).Reachable ⟨u, hu⟩ ⟨w, hw⟩ :=
    (show (G.induce Aᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv).reachable.trans
      (show (G.induce Aᶜ).Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw).reachable
  exact hnuw (hc ⟨u, hu⟩ ⟨w, hw⟩ (fun e => huw (congrArg Subtype.val e)) hr)

/-- A graph on at most three vertices has no vertex of degree exceeding `3`. -/
private theorem degree_le_three {m : ℕ} (hm : m ≤ 3) (G : SimpleGraph (Fin m)) (v : Fin m)
    [Fintype (G.neighborSet v)] : G.degree v ≤ 3 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  exact (Fintype.card_le_of_injective _ Subtype.val_injective).trans (by simpa using hm)

/-- The two-vertex graph with the single edge `0 - 1`, drawn as a horizontal segment, is
planar. -/
private theorem edge_isPlanar : (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).IsPlanar := by
  right
  refine ⟨![(0, 0), (1, 0)], ?_, ?_, ?_⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  · intro v w h
    fin_cases v <;> fin_cases w <;> simp_all [Cslib.Complexity.Karp.edgeGraph]
  · intro v w x y h₁ h₂ hne
    exfalso
    apply hne
    fin_cases v <;> fin_cases w <;> fin_cases x <;> fin_cases y <;>
      first
      | rfl
      | exact Set.pair_comm _ _
      | simp_all [Cslib.Complexity.Karp.edgeGraph]

/-- The single edge `0 - 1`. -/
private abbrev edge : MonopolarityInstance := (2, [(0, 1)])

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : MonopolarityInstance := (3, [(0, 1), (1, 2), (0, 2)])

/-- The star `K_{1,4}` with centre `0`. -/
private abbrev star : MonopolarityInstance := (5, [(0, 1), (0, 2), (0, 3), (0, 4)])

/-- A triangle-free graph on eight vertices that is not monopolar; vertices `0` and `1` have
degree `4`. -/
private abbrev eight : MonopolarityInstance :=
  (8, [(0, 3), (0, 5), (0, 6), (0, 7), (1, 2), (1, 4), (1, 6), (1, 7), (2, 3), (2, 5), (3, 4)])

/-- The edge is a planar, triangle-free graph of maximum degree at most `3`. -/
private theorem edge_wellFormed : WellFormed edge := by
  refine ⟨by decide, edge_isPlanar, SimpleGraph.cliqueFree_of_card_lt (by simp), fun v => ?_⟩
  classical
  convert degree_le_three (by decide) _ v

/-- The edge is monopolar, and the decision problem accepts it. -/
example : monopolarityTriangleFreePlanarSubcubicDec (bitEncode edge) = true := by
  have hf : MonopolarityFeasible edge := isMonopolar_of_adj _ fun u v h => by
    fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  simp [monopolarityTriangleFreePlanarSubcubicDec, bitDecode_bitEncode, edge_wellFormed, hf]

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 100000 in
/-- The feasibility predicate is not trivial: it rejects the eight-vertex triangle-free graph
(checked over all `256` vertex subsets), which the degree bound keeps out of this problem. -/
example : ¬ MonopolarityFeasible eight := by
  apply not_isMonopolar
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  decide

/-- Malformed: the triangle is monopolar (no stable set is needed), so the feasibility predicate
accepts it, but it is not triangle-free; the decision problem rejects it. -/
example : MonopolarityFeasible triangle ∧
    monopolarityTriangleFreePlanarSubcubicDec (bitEncode triangle) = false := by
  have hadj : ∀ u v : Fin 3, u ≠ v → (Graph triangle).Adj u v := fun u v h => by
    fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hw : ¬ WellFormed triangle := fun h => h.2.2.1 Finset.univ
    ⟨fun x _ y _ hxy => hadj x y hxy, by simp⟩
  exact ⟨isMonopolar_of_adj _ hadj,
    by simp [monopolarityTriangleFreePlanarSubcubicDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the centre of the star `K_{1,4}` has degree `4`. The leaves form a stable set
whose complement is a single vertex, so the feasibility predicate accepts the star; the decision
problem rejects it. -/
example : MonopolarityFeasible star ∧
    monopolarityTriangleFreePlanarSubcubicDec (bitEncode star) = false := by
  have hadj : ∀ u v : Fin 5, (Graph star).Adj u v ↔
      u ≠ v ∧ (u = 0 ∨ v = 0) := fun u v => by
    fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hw : ¬ WellFormed star := by
    rintro ⟨-, -, -, hdeg⟩
    classical
    have h0 := hdeg 0
    have hsub : ({1, 2, 3, 4} : Finset (Fin 5)) ⊆ (Graph star).neighborFinset 0 := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset, hadj]
      fin_cases w <;> simp_all
    have := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at this
    simp at this
    omega
  refine ⟨⟨{v | v ≠ 0}, fun u hu v hv _ h => ?_, fun u v huv _ => ?_⟩, ?_⟩
  · exact (hadj u v).1 h |>.2.elim hu hv
  · exact absurd (Subtype.ext ((Set.mem_compl_iff _ _).1 u.2 |> not_not.1 |>.trans
      ((Set.mem_compl_iff _ _).1 v.2 |> not_not.1).symm)) huv
  · simp [monopolarityTriangleFreePlanarSubcubicDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : monopolarityTriangleFreePlanarSubcubicDec [true] = false := by
  have h : bitDecode (α := MonopolarityInstance) [true] = none := rfl
  simp [monopolarityTriangleFreePlanarSubcubicDec, h]

end MetaMathlibExt.Complexity.NPComplete.MonopolarityTriangleFreePlanarSubcubic
