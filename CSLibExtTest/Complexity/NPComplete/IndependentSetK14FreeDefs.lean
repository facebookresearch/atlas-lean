/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetK14FreeDefs

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetK14Free

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TriangleFreeIndependentSetInstance) :
    independentSetK14FreeDec (bitEncode i) = true ↔
      WellFormed i ∧ TriangleFreeIndependentSetFeasible i := by
  simp [independentSetK14FreeDec, bitDecode_bitEncode]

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


/-- The path `0 - 1 - 2 - 3` with bound `K = 2`. -/
private abbrev p4 : TriangleFreeIndependentSetInstance :=
  (4, [(0, 1), (1, 2), (2, 3)], 2)

/-- The same path with bound `K = 3`. -/
private abbrev p4Three : TriangleFreeIndependentSetInstance :=
  (4, [(0, 1), (1, 2), (2, 3)], 3)

/-- The path with bound `K = 0`. -/
private abbrev p4Zero : TriangleFreeIndependentSetInstance :=
  (4, [(0, 1), (1, 2), (2, 3)], 0)

/-- The path with the edge `0 - 1` listed twice, and `K = 2`. -/
private abbrev p4Dup : TriangleFreeIndependentSetInstance :=
  (4, [(0, 1), (0, 1), (1, 2), (2, 3)], 2)

/-- The star `K_1,4` with center `0`, leaves `1` to `4`, and bound `K = 4`. -/
private abbrev star : TriangleFreeIndependentSetInstance :=
  (5, [(0, 1), (0, 2), (0, 3), (0, 4)], 4)

/-- Four vertices leave no room for an induced `K_1,4`. -/
private theorem free_of_card (i : TriangleFreeIndependentSetInstance) (h : i.1 < 5) :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 4)).IsIndContained (Graph i) := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this
  omega

/-- The ends `0` and `2` of the edge-free pair are independent. -/
private theorem p4_feasible : TriangleFreeIndependentSetFeasible p4 :=
  ⟨{0, 2}, by decide, indep_of _ _ (by decide)⟩

/-- Any three vertices of the path include two consecutive ones. -/
private theorem p4Three_infeasible : ¬ TriangleFreeIndependentSetFeasible p4Three := by
  rintro ⟨s, hs, hind⟩
  have h : ∀ s : Finset (Fin 4), 3 ≤ s.card → ∃ u ∈ s, ∃ w ∈ s, (Graph p4Three).Adj u w := by
    decide
  obtain ⟨u, hu, w, hw, huw⟩ := h s hs
  exact hind hu hw huw.ne huw

/-- The four leaves of the star are independent. -/
private theorem star_feasible : TriangleFreeIndependentSetFeasible star :=
  ⟨{1, 2, 3, 4}, by decide, indep_of _ _ (by decide)⟩

/-- The decision problem accepts the path with `K = 2`. -/
example : independentSetK14FreeDec (bitEncode p4) = true := by
  have hw : WellFormed p4 := ⟨by decide, free_of_card _ (by decide), by decide, by decide⟩
  simp [independentSetK14FreeDec, bitDecode_bitEncode, hw, p4_feasible]

/-- The path with `K = 3` is well formed but has no independent set of size `3`: rejected. -/
example : independentSetK14FreeDec (bitEncode p4Three) = false := by
  have hw : WellFormed p4Three := ⟨by decide, free_of_card _ (by decide), by decide, by decide⟩
  simp [independentSetK14FreeDec, bitDecode_bitEncode, hw, p4Three_infeasible]

/-- The star `K_1,4` has an independent set of size `4`, but it is itself an induced `K_1,4`
(center to `0`, leaves to `1` to `4`), so the problem rejects it. -/
example : TriangleFreeIndependentSetFeasible star ∧
    independentSetK14FreeDec (bitEncode star) = false := by
  have h : ∀ a b : Fin 1 ⊕ Fin 4, (Graph star).Adj (Sum.elim (fun _ => 0) Fin.succ a)
      (Sum.elim (fun _ => 0) Fin.succ b) ↔ (completeBipartiteGraph (Fin 1) (Fin 4)).Adj a b := by
    simp only [completeBipartiteGraph_adj]
    decide
  have hc : (completeBipartiteGraph (Fin 1) (Fin 4)).IsIndContained (Graph star) :=
    ⟨⟨⟨fun x => Sum.elim (fun _ => 0) Fin.succ x, by decide⟩, fun {a b} => h a b⟩⟩
  have hw : ¬ WellFormed star := fun h => h.2.1 hc
  exact ⟨star_feasible, by simp [independentSetK14FreeDec, bitDecode_bitEncode, hw]⟩

/-- `K = 0` is malformed although the empty set is independent. -/
example : TriangleFreeIndependentSetFeasible p4Zero ∧ ¬ WellFormed p4Zero :=
  ⟨⟨∅, le_rfl, by simp⟩, fun h => absurd h.2.2.1 (by decide)⟩

/-- A repeated edge is malformed although the path keeps its independent set `{0, 2}`. -/
example : TriangleFreeIndependentSetFeasible p4Dup ∧ ¬ WellFormed p4Dup :=
  ⟨⟨{0, 2}, by decide, indep_of _ _ (by decide)⟩, fun h => absurd h.1 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : independentSetK14FreeDec [true] = false := by
  have h : bitDecode (α := TriangleFreeIndependentSetInstance) [true] = none := rfl
  simp [independentSetK14FreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.IndependentSetK14Free
