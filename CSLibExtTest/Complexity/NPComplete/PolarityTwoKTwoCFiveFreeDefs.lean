/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFreeDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PolarityTriangleFree (IsPolar)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PolarityTwoKTwoCFiveFreeInstance) :
    polarityTwoKTwoCFiveFreeDec (bitEncode i) = true ↔
      WellFormed i ∧ PolarityTwoKTwoCFiveFreeFeasible i := by
  simp [polarityTwoKTwoCFiveFreeDec, bitDecode_bitEncode]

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

/-- A graph is polar when the vertices with `p v = true` induce a complete multipartite graph
(non-adjacency is transitive there) and the others are pairwise adjacent. -/
private theorem isPolar_of_part {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Bool)
    (hA : ∀ a b c, p a = true → p b = true → p c = true → ¬ G.Adj a b → ¬ G.Adj b c →
      ¬ G.Adj a c)
    (hB : ∀ u v, p u = false → p v = false → u ≠ v → G.Adj u v) : IsPolar G :=
  ⟨{v | p v = true}, ⟨fun a b c => hA a.1 b.1 c.1 a.2 b.2 c.2⟩, fun u v huv _ =>
    hB u.1 v.1 (Bool.eq_false_iff.2 u.2) (Bool.eq_false_iff.2 v.2) fun e => huv (Subtype.ext e)⟩

/-- The single edge `0 - 1`. -/
private abbrev edge : PolarityTwoKTwoCFiveFreeInstance := (2, [(0, 1)])

/-- A triangle `0, 1, 2` and a disjoint edge `3 - 4`. -/
private abbrev triangleEdge : PolarityTwoKTwoCFiveFreeInstance :=
  (5, [(0, 1), (1, 2), (0, 2), (3, 4)])

/-- The five-cycle `0 - 1 - 2 - 3 - 4 - 0`. -/
private abbrev pentagon : PolarityTwoKTwoCFiveFreeInstance :=
  (5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)])

/-- A graph on seven vertices that is not polar. -/
private abbrev seven : PolarityTwoKTwoCFiveFreeInstance :=
  (7, [(0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4)])

/-- Adjacency in the seven-vertex graph, read off a bit mask: bit `7u + v` is set exactly when
`u` and `v` are adjacent. -/
private theorem seven_adj (u v : Fin 7) :
    (Graph seven).Adj u v ↔ Nat.testBit 13368935754360 (7 * u + v) = true := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  revert u v
  decide

/-- A graph on fewer vertices than a pattern does not contain it. -/
private theorem not_indContained_of_card {W : Type} [Fintype W] {m : ℕ} (H : SimpleGraph W)
    (G : SimpleGraph (Fin m)) (h : m < Fintype.card W) : ¬ H.IsIndContained G := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this
  omega

/-- The edge is well formed: it has too few vertices for `2K₂` or `C₅`. -/
private theorem edge_wellFormed : WellFormed edge :=
  ⟨by decide, not_indContained_of_card _ _ (by simp), not_indContained_of_card _ _ (by simp)⟩

/-- The edge is a clique, hence polar; the decision problem accepts it. -/
example : polarityTwoKTwoCFiveFreeDec (bitEncode edge) = true := by
  have hf : PolarityTwoKTwoCFiveFreeFeasible edge := isPolar_of_adj _ fun u v h => by
    fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  simp [polarityTwoKTwoCFiveFreeDec, bitDecode_bitEncode, edge_wellFormed, hf]

set_option synthInstance.maxSize 4096 in
/-- The feasibility predicate is not trivial: it rejects the seven-vertex graph (checked over
all `128` vertex subsets). -/
example : ¬ PolarityTwoKTwoCFiveFreeFeasible seven := by
  apply not_isPolar
  simp only [seven_adj]
  decide +kernel

set_option synthInstance.maxSize 4096 in
/-- Malformed: the triangle with a disjoint edge contains an induced `2K₂`. The triangle is
complete multipartite and the edge is a clique, so the feasibility predicate accepts it; the
decision problem rejects it. -/
example : PolarityTwoKTwoCFiveFreeFeasible triangleEdge ∧
    polarityTwoKTwoCFiveFreeDec (bitEncode triangleEdge) = false := by
  have hf : PolarityTwoKTwoCFiveFreeFeasible triangleEdge := by
    apply isPolar_of_part _ fun v => decide ((v : ℕ) ≤ 2)
    all_goals simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    all_goals decide
  have hemb : (SimpleGraph.pathGraph 2 ⊕g SimpleGraph.pathGraph 2) ↪g Graph triangleEdge :=
    { toFun := Sum.elim (fun i => ⟨i, show (i : ℕ) < 5 by omega⟩)
        (fun i => ⟨i + 3, show (i : ℕ) + 3 < 5 by omega⟩)
      inj' := by decide
      map_rel_iff' := fun {a b} => by
        rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
          simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.pathGraph_adj] }
  have hw : ¬ WellFormed triangleEdge := fun h => h.2.1 ⟨hemb⟩
  exact ⟨hf, by simp [polarityTwoKTwoCFiveFreeDec, bitDecode_bitEncode, hw]⟩

set_option synthInstance.maxSize 4096 in
/-- Malformed: the five-cycle is an induced `C₅`. The path `0 - 1 - 2` is complete bipartite
and `3 - 4` is a clique, so the feasibility predicate accepts it; the decision problem rejects
it. -/
example : PolarityTwoKTwoCFiveFreeFeasible pentagon ∧
    polarityTwoKTwoCFiveFreeDec (bitEncode pentagon) = false := by
  have hf : PolarityTwoKTwoCFiveFreeFeasible pentagon := by
    apply isPolar_of_part _ fun v => decide ((v : ℕ) ≤ 2)
    all_goals simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    all_goals decide
  have hc : Graph pentagon = SimpleGraph.cycleGraph 5 := by
    ext u v
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hw : ¬ WellFormed pentagon := fun h => h.2.2 (by rw [hc])
  exact ⟨hf, by simp [polarityTwoKTwoCFiveFreeDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : polarityTwoKTwoCFiveFreeDec [true] = false := by
  have h : bitDecode (α := PolarityTwoKTwoCFiveFreeInstance) [true] = none := rfl
  simp [polarityTwoKTwoCFiveFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFree
