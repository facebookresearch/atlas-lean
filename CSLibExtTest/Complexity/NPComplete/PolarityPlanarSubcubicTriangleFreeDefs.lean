/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PolarityPlanarSubcubicTriangleFreeDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PolarityPlanarSubcubicTriangleFree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PolarityTriangleFree

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PolarityTriangleFreeInstance) :
    polarityPlanarSubcubicTriangleFreeDec (bitEncode i) = true ↔
      MonopolarityTriangleFreePlanarSubcubic.WellFormed i ∧ PolarityTriangleFreeFeasible i := by
  simp [polarityPlanarSubcubicTriangleFreeDec, bitDecode_bitEncode]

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
private abbrev edge : PolarityTriangleFreeInstance := (2, [(0, 1)])

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : PolarityTriangleFreeInstance := (3, [(0, 1), (1, 2), (0, 2)])

/-- The star `K_{1,4}` with centre `0`. -/
private abbrev star : PolarityTriangleFreeInstance := (5, [(0, 1), (0, 2), (0, 3), (0, 4)])

/-- A triangle-free graph on eight vertices that is not polar; vertices `0` and `1` have degree
`4`. -/
private abbrev eight : PolarityTriangleFreeInstance :=
  (8, [(0, 3), (0, 5), (0, 6), (0, 7), (1, 2), (1, 4), (1, 6), (1, 7), (2, 3), (2, 5), (3, 4)])

/-- Adjacency in the eight-vertex graph, read off a bit mask: bit `8u + v` is set exactly when
`u` and `v` are adjacent. -/
private theorem eight_adj (u v : Fin 8) :
    (PolarityTriangleFree.Graph eight).Adj u v ↔
      Nat.testBit 217022747906856168 (8 * u + v) = true := by
  simp only [PolarityTriangleFree.Graph, Cslib.Complexity.Karp.edgeGraph,
    SimpleGraph.fromRel_adj]
  revert u v
  decide

/-- The edge is a planar, triangle-free graph of maximum degree at most `3`. -/
private theorem edge_wellFormed : MonopolarityTriangleFreePlanarSubcubic.WellFormed edge := by
  refine ⟨by decide, edge_isPlanar, SimpleGraph.cliqueFree_of_card_lt (by simp), fun v => ?_⟩
  classical
  convert degree_le_three (by decide) _ v

/-- The edge is a clique, hence polar; the decision problem accepts it. -/
example : polarityPlanarSubcubicTriangleFreeDec (bitEncode edge) = true := by
  have hf : PolarityTriangleFreeFeasible edge := isPolar_of_adj _ fun u v h => by
    fin_cases u <;> fin_cases v <;>
      simp_all [PolarityTriangleFree.Graph, Cslib.Complexity.Karp.edgeGraph]
  simp [polarityPlanarSubcubicTriangleFreeDec, bitDecode_bitEncode, edge_wellFormed, hf]

set_option synthInstance.maxSize 4096 in
/-- The feasibility predicate is not trivial: it rejects the eight-vertex triangle-free graph
(checked over all `256` vertex subsets), which the degree bound keeps out of this problem. -/
example : ¬ PolarityTriangleFreeFeasible eight := by
  apply not_isPolar
  simp only [eight_adj]
  decide +kernel

/-- Malformed: the triangle is polar (a single clique), so the feasibility predicate accepts it,
but it is not triangle-free; the decision problem rejects it. -/
example : PolarityTriangleFreeFeasible triangle ∧
    polarityPlanarSubcubicTriangleFreeDec (bitEncode triangle) = false := by
  have hadj : ∀ u v : Fin 3, u ≠ v → (PolarityTriangleFree.Graph triangle).Adj u v :=
    fun u v h => by
      fin_cases u <;> fin_cases v <;>
        simp_all [PolarityTriangleFree.Graph, Cslib.Complexity.Karp.edgeGraph]
  have hw : ¬ MonopolarityTriangleFreePlanarSubcubic.WellFormed triangle := fun h =>
    h.2.2.1 Finset.univ ⟨fun x _ y _ hxy => hadj x y hxy, by simp⟩
  exact ⟨isPolar_of_adj _ hadj,
    by simp [polarityPlanarSubcubicTriangleFreeDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the centre of the star `K_{1,4}` has degree `4`. Its leaves induce no edge, a
complete multipartite graph with one part, and the centre alone is a clique, so the feasibility
predicate accepts the star; the decision problem rejects it. -/
example : PolarityTriangleFreeFeasible star ∧
    polarityPlanarSubcubicTriangleFreeDec (bitEncode star) = false := by
  have hadj : ∀ u v : Fin 5, (PolarityTriangleFree.Graph star).Adj u v ↔
      u ≠ v ∧ (u = 0 ∨ v = 0) := fun u v => by
    fin_cases u <;> fin_cases v <;>
      simp [PolarityTriangleFree.Graph, Cslib.Complexity.Karp.edgeGraph]
  have hw : ¬ MonopolarityTriangleFreePlanarSubcubic.WellFormed star := by
    rintro ⟨-, -, -, hdeg⟩
    classical
    have h0 := hdeg 0
    have hsub : ({1, 2, 3, 4} : Finset (Fin 5)) ⊆
        (MonopolarityTriangleFreePlanarSubcubic.Graph star).neighborFinset 0 := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset]
      exact (hadj 0 w).2 (by fin_cases w <;> simp_all)
    have := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at this
    simp at this
    omega
  refine ⟨⟨{v | v ≠ 0}, ⟨fun a b c hab hbc => ?_⟩, fun u v huv _ => ?_⟩, ?_⟩
  · intro hac
    exact (((hadj a.1 c.1).1 hac).2.elim a.2 c.2)
  · exact absurd (Subtype.ext ((Set.mem_compl_iff _ _).1 u.2 |> not_not.1 |>.trans
      ((Set.mem_compl_iff _ _).1 v.2 |> not_not.1).symm)) huv
  · simp [polarityPlanarSubcubicTriangleFreeDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : polarityPlanarSubcubicTriangleFreeDec [true] = false := by
  have h : bitDecode (α := PolarityTriangleFreeInstance) [true] = none := rfl
  simp [polarityPlanarSubcubicTriangleFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.PolarityPlanarSubcubicTriangleFree
