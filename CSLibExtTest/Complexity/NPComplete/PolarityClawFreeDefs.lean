/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PolarityClawFreeDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PolarityClawFree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFree

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PolarityTwoKTwoCFiveFreeInstance) :
    polarityClawFreeDec (bitEncode i) = true ↔
      WellFormed i ∧ PolarityTwoKTwoCFiveFreeFeasible i := by
  simp [polarityClawFreeDec, bitDecode_bitEncode]

/-- A graph in which any two distinct vertices are adjacent is polar: the empty part is complete
multipartite, and the whole graph is a single clique. -/
private theorem isPolar_of_adj {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ u v, u ≠ v → G.Adj u v) : PolarityTriangleFree.IsPolar G :=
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
    ¬ PolarityTriangleFree.IsPolar G := by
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
private abbrev edge : PolarityTwoKTwoCFiveFreeInstance := (2, [(0, 1)])

/-- The claw `K_{1,3}` with centre `0`. -/
private abbrev claw : PolarityTwoKTwoCFiveFreeInstance := (4, [(0, 1), (0, 2), (0, 3)])

/-- A claw-free graph on seven vertices that is not polar. -/
private abbrev seven : PolarityTwoKTwoCFiveFreeInstance :=
  (7, [(0, 3), (0, 5), (0, 6), (1, 2), (1, 4), (1, 6), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5)])

/-- Adjacency in the seven-vertex graph, read off a bit mask: bit `7u + v` is set exactly when
`u` and `v` are adjacent. -/
private theorem seven_adj (u v : Fin 7) :
    (Graph seven).Adj u v ↔ Nat.testBit 13644686338664 (7 * u + v) = true := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  revert u v
  decide

/-- The edge is claw-free and, as a clique, polar; the decision problem accepts it. -/
example : polarityClawFreeDec (bitEncode edge) = true := by
  have hw : WellFormed edge := by
    refine ⟨by decide, ?_⟩
    rintro ⟨c, l₁, l₂, l₃, -, -, -, h12, h13, h23, -⟩
    fin_cases l₁ <;> fin_cases l₂ <;> fin_cases l₃ <;> simp_all
  have hf : PolarityTwoKTwoCFiveFreeFeasible edge := isPolar_of_adj _ fun u v h => by
    fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  simp [polarityClawFreeDec, bitDecode_bitEncode, hw, hf]

set_option synthInstance.maxSize 4096 in
/-- The seven-vertex graph is not polar (checked over all `128` vertex subsets). -/
private theorem seven_infeasible : ¬ PolarityTwoKTwoCFiveFreeFeasible seven := by
  apply not_isPolar
  simp only [seven_adj]
  decide +kernel

set_option synthInstance.maxSize 4096 in
/-- The seven-vertex graph is simple and claw-free: no vertex has three pairwise non-adjacent
neighbours. -/
private theorem seven_wellFormed : WellFormed seven := by
  refine ⟨by decide, ?_⟩
  unfold SimpleGraph.IsClawFree
  simp only [seven_adj]
  decide +kernel

/-- The decision problem rejects the well-formed seven-vertex graph. -/
example : WellFormed seven ∧ polarityClawFreeDec (bitEncode seven) = false :=
  ⟨seven_wellFormed, by simp [polarityClawFreeDec, bitDecode_bitEncode, seven_infeasible]⟩

/-- Malformed: the claw itself. Its leaves induce no edge, a complete multipartite graph with one
part, and the centre alone is a clique, so the feasibility predicate accepts it; the claw-free
clause rejects it. -/
example : PolarityTwoKTwoCFiveFreeFeasible claw ∧
    polarityClawFreeDec (bitEncode claw) = false := by
  have hadj : ∀ u v : Fin 4, (Graph claw).Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0) := fun u v => by
    fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hw : ¬ WellFormed claw := fun h => h.2
    ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
      (hadj 0 1).2 (by decide), (hadj 0 2).2 (by decide), (hadj 0 3).2 (by decide),
      fun e => by simp [hadj] at e, fun e => by simp [hadj] at e, fun e => by simp [hadj] at e⟩
  refine ⟨⟨{v | v ≠ 0}, ⟨fun a b c hab hbc => ?_⟩, fun u v huv _ => ?_⟩, ?_⟩
  · intro hac
    exact (((hadj a.1 c.1).1 hac).2.elim a.2 c.2)
  · exact absurd (Subtype.ext ((Set.mem_compl_iff _ _).1 u.2 |> not_not.1 |>.trans
      ((Set.mem_compl_iff _ _).1 v.2 |> not_not.1).symm)) huv
  · simp [polarityClawFreeDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : polarityClawFreeDec [true] = false := by
  have h : bitDecode (α := PolarityTwoKTwoCFiveFreeInstance) [true] = none := rfl
  simp [polarityClawFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.PolarityClawFree
