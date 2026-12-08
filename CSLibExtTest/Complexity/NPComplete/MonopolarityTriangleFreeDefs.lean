/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MonopolarityTriangleFreeDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MonopolarityTriangleFree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MonopolarityTriangleFreeInstance) :
    monopolarityTriangleFreeDec (bitEncode i) = true ↔
      WellFormed i ∧ MonopolarityTriangleFreeFeasible i := by
  simp [monopolarityTriangleFreeDec, bitDecode_bitEncode]

/-- The single edge `0 - 1`. -/
private abbrev edge : MonopolarityTriangleFreeInstance := (2, [(0, 1)])

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : MonopolarityTriangleFreeInstance := (3, [(0, 1), (1, 2), (0, 2)])

/-- A triangle-free graph on eight vertices that is not monopolar. -/
private abbrev eight : MonopolarityTriangleFreeInstance :=
  (8, [(0, 3), (0, 5), (0, 6), (0, 7), (1, 2), (1, 4), (1, 6), (1, 7), (2, 3), (2, 5), (3, 4)])

/-- A graph in which any two distinct vertices are adjacent is monopolar: take the empty stable
set. -/
private theorem isMonopolar_of_adj {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ u v, u ≠ v → G.Adj u v) : ThreeColorabilityMonopolar.IsMonopolar G :=
  ⟨∅, by simp, fun u v huv _ => h u.1 v.1 fun e => huv (Subtype.ext e)⟩

/-- A graph is not monopolar when the complement of every independent set, given by its
indicator `s`, contains an induced path `u - v - w`. -/
private theorem not_isMonopolar {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ s : Fin n → Bool, (∀ u v, s u = true → s v = true → ¬ G.Adj u v) →
      ∃ u v w, s u = false ∧ s v = false ∧ s w = false ∧ u ≠ w ∧ G.Adj u v ∧ G.Adj v w ∧
        ¬ G.Adj u w) :
    ¬ ThreeColorabilityMonopolar.IsMonopolar G := by
  classical
  rintro ⟨A, hA, hc⟩
  obtain ⟨u, v, w, hu, hv, hw, huw, huv, hvw, hnuw⟩ := h (fun x => decide (x ∈ A))
    (fun u v hu hv hadj => hA (by simpa using hu) (by simpa using hv) hadj.ne hadj)
  simp only [decide_eq_false_iff_not] at hu hv hw
  have hr : (G.induce Aᶜ).Reachable ⟨u, hu⟩ ⟨w, hw⟩ :=
    (show (G.induce Aᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv).reachable.trans
      (show (G.induce Aᶜ).Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw).reachable
  exact hnuw (hc ⟨u, hu⟩ ⟨w, hw⟩ (fun e => huw (congrArg Subtype.val e)) hr)

/-- A graph with no three pairwise adjacent vertices has no triangle. -/
private theorem cliqueFree_three {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → False) : G.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hs
  exact h a b c hab hac hbc

/-- The edge is well formed. -/
private theorem edge_wellFormed : WellFormed edge :=
  ⟨by decide, SimpleGraph.cliqueFree_of_card_lt (by simp)⟩

/-- The edge is monopolar, and the decision problem accepts it. -/
example : monopolarityTriangleFreeDec (bitEncode edge) = true := by
  have hf : MonopolarityTriangleFreeFeasible edge := isMonopolar_of_adj _ fun u v h => by
    fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  simp [monopolarityTriangleFreeDec, bitDecode_bitEncode, edge_wellFormed, hf]

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 100000 in
/-- The eight-vertex graph is not monopolar: removing any stable set leaves an induced path on
three vertices (checked over all `256` vertex subsets). -/
private theorem eight_infeasible : ¬ MonopolarityTriangleFreeFeasible eight := by
  apply not_isMonopolar
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  decide

set_option synthInstance.maxSize 4096 in
/-- The eight-vertex graph is a simple triangle-free graph. -/
private theorem eight_wellFormed : WellFormed eight := by
  refine ⟨by decide, cliqueFree_three _ ?_⟩
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  decide

/-- The decision problem rejects the well-formed eight-vertex graph. -/
example : WellFormed eight ∧ monopolarityTriangleFreeDec (bitEncode eight) = false :=
  ⟨eight_wellFormed,
    by simp [monopolarityTriangleFreeDec, bitDecode_bitEncode, eight_infeasible]⟩

/-- Malformed: the triangle is monopolar, so the feasibility predicate accepts it, but it is not
triangle-free; the decision problem rejects it. -/
example : MonopolarityTriangleFreeFeasible triangle ∧
    monopolarityTriangleFreeDec (bitEncode triangle) = false := by
  have hadj : ∀ u v : Fin 3, u ≠ v → (Graph triangle).Adj u v := fun u v h => by
    fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hw : ¬ WellFormed triangle := fun h => h.2 Finset.univ
    ⟨fun x _ y _ hxy => hadj x y hxy, by simp⟩
  exact ⟨isMonopolar_of_adj _ hadj,
    by simp [monopolarityTriangleFreeDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : monopolarityTriangleFreeDec [true] = false := by
  have h : bitDecode (α := MonopolarityTriangleFreeInstance) [true] = none := rfl
  simp [monopolarityTriangleFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.MonopolarityTriangleFree
