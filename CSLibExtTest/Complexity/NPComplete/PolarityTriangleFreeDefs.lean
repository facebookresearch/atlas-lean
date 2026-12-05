/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PolarityTriangleFreeDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PolarityTriangleFree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PolarityTriangleFreeInstance) :
    polarityTriangleFreeDec (bitEncode i) = true ↔
      WellFormed i ∧ PolarityTriangleFreeFeasible i := by
  simp [polarityTriangleFreeDec, bitDecode_bitEncode]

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

/-- A graph with no three pairwise adjacent vertices has no triangle. -/
private theorem cliqueFree_three {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → False) : G.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hs
  exact h a b c hab hac hbc

/-- The single edge `0 - 1`. -/
private abbrev edge : PolarityTriangleFreeInstance := (2, [(0, 1)])

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : PolarityTriangleFreeInstance := (3, [(0, 1), (1, 2), (0, 2)])

/-- A triangle-free graph on eight vertices that is not polar. -/
private abbrev eight : PolarityTriangleFreeInstance :=
  (8, [(0, 3), (0, 5), (0, 6), (0, 7), (1, 2), (1, 4), (1, 6), (1, 7), (2, 3), (2, 5), (3, 4)])

/-- The edge is triangle-free and, as a clique, polar; the decision problem accepts it. -/
example : polarityTriangleFreeDec (bitEncode edge) = true := by
  have hw : WellFormed edge := ⟨by decide, SimpleGraph.cliqueFree_of_card_lt (by simp)⟩
  have hf : PolarityTriangleFreeFeasible edge := isPolar_of_adj _ fun u v h => by
    fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  simp [polarityTriangleFreeDec, bitDecode_bitEncode, hw, hf]

/-- Adjacency in the eight-vertex graph, read off a bit mask: bit `8u + v` is set exactly when
`u` and `v` are adjacent. -/
private theorem eight_adj (u v : Fin 8) :
    (Graph eight).Adj u v ↔ Nat.testBit 217022747906856168 (8 * u + v) = true := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  revert u v
  decide

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 100000 in
/-- The eight-vertex graph is not polar (checked over all `256` vertex subsets). -/
private theorem eight_infeasible : ¬ PolarityTriangleFreeFeasible eight := by
  apply not_isPolar
  simp only [eight_adj]
  decide +kernel

set_option synthInstance.maxSize 4096 in
/-- The eight-vertex graph is a simple triangle-free graph. -/
private theorem eight_wellFormed : WellFormed eight := by
  refine ⟨by decide, cliqueFree_three _ ?_⟩
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  decide

/-- The decision problem rejects the well-formed eight-vertex graph. -/
example : WellFormed eight ∧ polarityTriangleFreeDec (bitEncode eight) = false :=
  ⟨eight_wellFormed, by simp [polarityTriangleFreeDec, bitDecode_bitEncode, eight_infeasible]⟩

/-- Malformed: the triangle is polar (a single clique), so the feasibility predicate accepts it,
but it is not triangle-free; the decision problem rejects it. -/
example : PolarityTriangleFreeFeasible triangle ∧
    polarityTriangleFreeDec (bitEncode triangle) = false := by
  have hadj : ∀ u v : Fin 3, u ≠ v → (Graph triangle).Adj u v := fun u v h => by
    fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hw : ¬ WellFormed triangle := fun h => h.2 Finset.univ
    ⟨fun x _ y _ hxy => hadj x y hxy, by simp⟩
  exact ⟨isPolar_of_adj _ hadj, by simp [polarityTriangleFreeDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : polarityTriangleFreeDec [true] = false := by
  have h : bitDecode (α := PolarityTriangleFreeInstance) [true] = none := rfl
  simp [polarityTriangleFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.PolarityTriangleFree
