/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MonopolarityC4ToC8FreePlanarSubcubicDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.MonopolarityC4ToC8FreePlanarSubcubic

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MonopolarityInstance) :
    monopolarityC4ToC8FreePlanarSubcubicDec (bitEncode i) = true ↔
      WellFormed i ∧ MonopolarityFeasible i := by
  simp [monopolarityC4ToC8FreePlanarSubcubicDec, bitDecode_bitEncode]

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

/-- The complete graph on three vertices, drawn as a right triangle, is planar. -/
private theorem top_isPlanar : (⊤ : SimpleGraph (Fin 3)).IsPlanar := by
  right
  refine ⟨![(0, 0), (1, 0), (0, 1)], ?_, ?_, ?_⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  · intro v w h
    fin_cases v <;> fin_cases w <;> simp_all
  · intro v w x y h₁ h₂ hne p hp
    obtain ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩ := hp
    fin_cases v <;> fin_cases w <;> fin_cases x <;> fin_cases y <;>
      simp at h₁ h₂ hx hy hx' hy' ⊢ <;>
      first
      | exact absurd rfl hne
      | exact absurd (Set.pair_comm _ _) hne
      | (have e : p = (0, 0) := Prod.ext (by linarith) (by linarith)
         simp [e])
      | (have e : p = (1, 0) := Prod.ext (by linarith) (by linarith)
         simp [e])
      | (have e : p = (0, 1) := Prod.ext (by linarith) (by linarith)
         simp [e])

/-- A cycle of length at least `4` does not fit into a graph on at most three vertices. -/
private theorem cycle_not_indContained {m : ℕ} (hm : m ≤ 3) (G : SimpleGraph (Fin m)) (k : ℕ)
    (hk : 4 ≤ k) : ¬ (SimpleGraph.cycleGraph k).IsIndContained G := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this
  omega

/-- The single edge `0 - 1`. -/
private abbrev edge : MonopolarityInstance := (2, [(0, 1)])

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : MonopolarityInstance := (3, [(0, 1), (1, 2), (0, 2)])

/-- The square `0 - 1 - 2 - 3 - 0`. -/
private abbrev square : MonopolarityInstance := (4, [(0, 1), (1, 2), (2, 3), (0, 3)])

/-- The star `K_{1,4}` with centre `0`. -/
private abbrev star : MonopolarityInstance := (5, [(0, 1), (0, 2), (0, 3), (0, 4)])

/-- The wheel `W₄`: the square `1 - 3 - 2 - 4 - 1` and a hub `0` joined to all four. -/
private abbrev wheel : MonopolarityInstance :=
  (5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4)])

/-- The triangle instance draws the complete graph on three vertices. -/
private theorem triangle_graph : Graph triangle = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The edge is well formed. -/
private theorem edge_wellFormed : WellFormed edge := by
  refine ⟨by decide, edge_isPlanar, fun v => ?_, fun k hk _ =>
    cycle_not_indContained (m := 2) (by decide) _ k hk⟩
  classical
  convert degree_le_three (by decide) _ v

/-- The edge is monopolar, and the decision problem accepts it. -/
example : monopolarityC4ToC8FreePlanarSubcubicDec (bitEncode edge) = true := by
  have hf : MonopolarityFeasible edge := isMonopolar_of_adj _ fun u v h => by
    fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  simp [monopolarityC4ToC8FreePlanarSubcubicDec, bitDecode_bitEncode, edge_wellFormed, hf]

/-- Triangles are allowed: only induced cycles of length `4` to `8` are excluded, so the
triangle is well formed, and as a clique it is monopolar; the decision problem accepts it. -/
example : monopolarityC4ToC8FreePlanarSubcubicDec (bitEncode triangle) = true := by
  have hw : WellFormed triangle := by
    refine ⟨by decide, triangle_graph ▸ top_isPlanar, fun v => ?_, fun k hk _ =>
      cycle_not_indContained (m := 3) (by decide) _ k hk⟩
    classical
    convert degree_le_three (by decide) _ v
  have hf : MonopolarityFeasible triangle :=
    isMonopolar_of_adj _ fun u v h => triangle_graph ▸ (SimpleGraph.top_adj u v).2 h
  simp [monopolarityC4ToC8FreePlanarSubcubicDec, bitDecode_bitEncode, hw, hf]

set_option synthInstance.maxSize 4096 in
/-- The feasibility predicate is not trivial: it rejects the wheel `W₄` (checked over all `32`
vertex subsets), whose hub has degree `4`, so the wheel is no instance of this problem. -/
example : ¬ MonopolarityFeasible wheel := by
  apply not_isMonopolar
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  decide

/-- Malformed: the square is an induced `C₄`. The even vertices form a stable set and the odd
ones are not adjacent, so the feasibility predicate accepts it; the decision problem rejects
it. -/
example : MonopolarityFeasible square ∧
    monopolarityC4ToC8FreePlanarSubcubicDec (bitEncode square) = false := by
  have hadj : ∀ u v : Fin 4, (Graph square).Adj u v → (u : ℕ) % 2 ≠ (v : ℕ) % 2 :=
    fun u v h => by
      fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hw : ¬ WellFormed square := by
    have hsq : Graph square = SimpleGraph.cycleGraph 4 := by
      ext u v
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      fin_cases u <;> fin_cases v <;> decide
    exact fun h => h.2.2.2 4 le_rfl (by decide) (by rw [hsq])
  have hbot : (Graph square).induce ({v | (v : ℕ) % 2 = 0} : Set (Fin 4))ᶜ = ⊥ := by
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    intro h
    have hu : (u.1 : ℕ) % 2 ≠ 0 := u.2
    have hv : (v.1 : ℕ) % 2 ≠ 0 := v.2
    exact hadj u.1 v.1 h (by omega)
  refine ⟨⟨({v | (v : ℕ) % 2 = 0} : Set (Fin 4)), fun u hu v hv _ h =>
    hadj u v h (hu.trans hv.symm), fun u v huv hr => ?_⟩, ?_⟩
  · rw [hbot, SimpleGraph.reachable_bot] at hr
    exact absurd hr huv
  · simp [monopolarityC4ToC8FreePlanarSubcubicDec, bitDecode_bitEncode, hw]

/-- Malformed: the centre of the star `K_{1,4}` has degree `4`. The leaves form a stable set
whose complement is a single vertex, so the feasibility predicate accepts the star; the decision
problem rejects it. -/
example : MonopolarityFeasible star ∧
    monopolarityC4ToC8FreePlanarSubcubicDec (bitEncode star) = false := by
  have hadj : ∀ u v : Fin 5, (Graph star).Adj u v ↔
      u ≠ v ∧ (u = 0 ∨ v = 0) := fun u v => by
    fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hw : ¬ WellFormed star := by
    rintro ⟨-, -, hdeg, -⟩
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
  · simp [monopolarityC4ToC8FreePlanarSubcubicDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : monopolarityC4ToC8FreePlanarSubcubicDec [true] = false := by
  have h : bitDecode (α := MonopolarityInstance) [true] = none := rfl
  simp [monopolarityC4ToC8FreePlanarSubcubicDec, h]

end MetaMathlibExt.Complexity.NPComplete.MonopolarityC4ToC8FreePlanarSubcubic
