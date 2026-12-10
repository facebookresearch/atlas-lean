/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetBZeroCPGDefs

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetBZeroCPG

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : IndependentSetBZeroCPGInstance) :
    independentSetBZeroCPGDec (bitEncode i) = true ↔ WellFormed i ∧ IndependentSetBZeroCPGFeasible i := by
  simp [independentSetBZeroCPGDec, bitDecode_bitEncode]

/-- Well formedness asks for the `B₀-CPG` predicate of PARTITION INTO CLIQUES on `B₀-CPG` graphs,
whose module defines the segment encoding. -/
example (i : IndependentSetBZeroCPGInstance) :
    WellFormed i ↔
      (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
        PartitionIntoCliquesBZeroCPG.IsBZeroCPG (Graph i) ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1 :=
  Iff.rfl

/-- One vertex is a `B₀-CPG` graph: the horizontal segment from `(0, 0)` to `(1, 0)`. -/
private theorem one_isBZeroCPG (K : ℕ) :
    PartitionIntoCliquesBZeroCPG.IsBZeroCPG (Graph ((1, [], K) : IndependentSetBZeroCPGInstance)) :=
  ⟨fun _ => ((0, 0), (1, 0)), fun _ => ⟨by simp [Prod.lt_iff], Or.inr rfl⟩,
    fun u v h => absurd (Subsingleton.elim u v) h, fun u v h => absurd (Subsingleton.elim u v) h⟩

/-- The segments of the single edge: `(0, 0)–(1, 0)` and `(1, 0)–(2, 0)`. -/
private def edgeSeg : Fin 2 → (ℕ × ℕ) × (ℕ × ℕ)
  | 0 => ((0, 0), (1, 0))
  | 1 => ((1, 0), (2, 0))

/-- The single edge is a `B₀-CPG` graph: two horizontal segments meeting at `(1, 0)`, with no
common interior point. -/
private theorem edge_isBZeroCPG (K : ℕ) :
    PartitionIntoCliquesBZeroCPG.IsBZeroCPG
      (Graph ((2, [(0, 1)], K) : IndependentSetBZeroCPGInstance)) := by
  refine ⟨edgeSeg, fun v => ?_, fun u v huv => ?_, fun u v huv => ?_⟩
  · fin_cases v <;> exact ⟨by simp [edgeSeg, Prod.lt_iff], Or.inr rfl⟩
  · fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · ext ⟨a, b⟩
      simp [edgeSeg, PartitionIntoCliquesBZeroCPG.interiorPoints,
        PartitionIntoCliquesBZeroCPG.double]
      omega
    · ext ⟨a, b⟩
      simp [edgeSeg, PartitionIntoCliquesBZeroCPG.interiorPoints,
        PartitionIntoCliquesBZeroCPG.double]
      omega
    · exact absurd rfl huv
  · fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · exact ⟨fun _ => ⟨(1, 0), by simp [edgeSeg, Prod.le_def]⟩,
        fun _ => by simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩
    · exact ⟨fun _ => ⟨(1, 0), by simp [edgeSeg, Prod.le_def]⟩,
        fun _ => by simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩
    · exact absurd rfl huv

/-- The decision problem accepts one vertex with bound `1`. -/
example : independentSetBZeroCPGDec (bitEncode ((1, [], 1) : IndependentSetBZeroCPGInstance)) =
    true :=
  (dec_bitEncode _).2 ⟨⟨by decide, one_isBZeroCPG 1, by decide, by decide⟩,
    ⟨Finset.univ, by simp, fun a _ b _ h => absurd (Subsingleton.elim a b) h⟩⟩

/-- It rejects the single edge with bound `2`, a well-formed `B₀-CPG` graph whose two vertices
are adjacent. -/
example : WellFormed ((2, [(0, 1)], 2) : IndependentSetBZeroCPGInstance) ∧
    independentSetBZeroCPGDec (bitEncode ((2, [(0, 1)], 2) : IndependentSetBZeroCPGInstance)) =
      false := by
  have hinf :
      ¬ IndependentSetBZeroCPGFeasible ((2, [(0, 1)], 2) : IndependentSetBZeroCPGInstance) := by
    rintro ⟨s, hs, hind⟩
    have hu : s = Finset.univ := Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hs)
    have := hind (by simp [hu] : (0 : Fin 2) ∈ (s : Set (Fin 2)))
      (by simp [hu] : (1 : Fin 2) ∈ (s : Set (Fin 2))) (by decide)
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at this
  exact ⟨⟨by decide, edge_isBZeroCPG 2, by decide, by decide⟩, by
    simp [independentSetBZeroCPGDec, bitDecode_bitEncode, hinf]⟩

/-- It rejects a malformed feasible instance: with bound `0` the empty set is independent, and
only the requirement `0 < K` rejects it. -/
example : IndependentSetBZeroCPGFeasible ((1, [], 0) : IndependentSetBZeroCPGInstance) ∧
    independentSetBZeroCPGDec (bitEncode ((1, [], 0) : IndependentSetBZeroCPGInstance)) =
      false := by
  have hw : ¬ WellFormed ((1, [], 0) : IndependentSetBZeroCPGInstance) := fun h =>
    absurd h.2.2.1 (by decide)
  exact ⟨⟨∅, by simp, by simp⟩, by simp [independentSetBZeroCPGDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the bound `2` exceeds the one vertex. -/
example : ¬ WellFormed ((1, [], 2) : IndependentSetBZeroCPGInstance) := fun h =>
  absurd h.2.2.2 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : independentSetBZeroCPGDec [true] = false := by
  have h : bitDecode (α := IndependentSetBZeroCPGInstance) [true] = none := rfl
  simp [independentSetBZeroCPGDec, h]

end MetaMathlibExt.Complexity.NPComplete.IndependentSetBZeroCPG
