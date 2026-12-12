/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaxDirectedCutDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MaxDirectedCut

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MaxDirectedCutInstance) :
    maxDirectedCutDec (bitEncode i) = true ↔ WellFormed i ∧ MaxDirectedCutFeasible i := by
  simp [maxDirectedCutDec, bitDecode_bitEncode]

/-- A Fin-pair whose values are `(0, 1)` is the pair `(0, 1)`. -/
private theorem pair_eq {a b : Fin 2} (ha : (a : ℕ) = 0) (hb : (b : ℕ) = 1) :
    (a, b) = ((0 : Fin 2), (1 : Fin 2)) :=
  Prod.ext (Fin.ext ha) (Fin.ext hb)

/-- With the single arc `0 → 1`, every cut has at most one arc. -/
private theorem edge_cutSize_le (K : ℕ) (V₁ : Finset (Fin 2)) :
    cutSize ((2, [(0, 1)], K) : MaxDirectedCutInstance) V₁ ≤ 1 := by
  unfold cutSize
  refine (Finset.card_le_card fun p hp => ?_).trans (Finset.card_singleton ((0 : Fin 2),
      (1 : Fin 2))).le
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Graph, List.mem_singleton,
    Prod.mk.injEq] at hp
  rw [Finset.mem_singleton]
  exact pair_eq hp.1.1 hp.1.2

/-- The side `{0}` is left by the arc `0 → 1`. -/
private theorem edge_cutSize_zero (K : ℕ) :
    1 ≤ cutSize ((2, [(0, 1)], K) : MaxDirectedCutInstance) {0} := by
  unfold cutSize
  exact Finset.one_le_card.mpr ⟨((0 : Fin 2), (1 : Fin 2)), by simp [Graph]⟩

/-- The single arc with bound `1` is well formed and cut by `{0}`: the decision problem
accepts. -/
example : maxDirectedCutDec (bitEncode ((2, [(0, 1)], 1) : MaxDirectedCutInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 1) : MaxDirectedCutInstance) := by
    unfold WellFormed; decide
  have hf : MaxDirectedCutFeasible ((2, [(0, 1)], 1) : MaxDirectedCutInstance) :=
    ⟨{0}, edge_cutSize_zero 1⟩
  simp [maxDirectedCutDec, bitDecode_bitEncode, hw, hf]

/-- One arc cannot give a cut of two arcs: the well-formed bound `2` is rejected. -/
example : WellFormed ((2, [(0, 1)], 2) : MaxDirectedCutInstance) ∧
    maxDirectedCutDec (bitEncode ((2, [(0, 1)], 2) : MaxDirectedCutInstance)) = false := by
  have h : ¬ MaxDirectedCutFeasible ((2, [(0, 1)], 2) : MaxDirectedCutInstance) :=
    fun ⟨V₁, hV⟩ => absurd (hV.trans (edge_cutSize_le 2 V₁)) (by decide)
  exact ⟨by unfold WellFormed; decide, by simp [maxDirectedCutDec, bitDecode_bitEncode, h]⟩

/-- Direction matters: the side `{1}` is entered, not left, by the arc `0 → 1`, so its cut is
empty. -/
example : cutSize ((2, [(0, 1)], 1) : MaxDirectedCutInstance) {1} = 0 := by
  unfold cutSize
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun p hp => ?_)
  obtain ⟨a, b⟩ := p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Graph, List.mem_singleton,
    Prod.mk.injEq, Finset.mem_singleton] at hp
  exact absurd (congrArg Fin.val hp.2.1) (by simp [hp.1.1])

/-- The two opposite arcs `0 → 1` and `1 → 0` are allowed together, but a side is left by at
most one of them: the well-formed bound `2` is rejected. -/
example : WellFormed ((2, [(0, 1), (1, 0)], 2) : MaxDirectedCutInstance) ∧
    ¬ MaxDirectedCutFeasible ((2, [(0, 1), (1, 0)], 2) : MaxDirectedCutInstance) := by
  refine ⟨by unfold WellFormed; decide, fun ⟨V₁, hV⟩ => ?_⟩
  have h1 : cutSize ((2, [(0, 1), (1, 0)], 2) : MaxDirectedCutInstance) V₁ ≤ 1 := by
    unfold cutSize
    refine Finset.card_le_one.mpr fun p hp q hq => ?_
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Graph, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at hp hq
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all
  exact absurd (hV.trans h1) (by decide)

/-- The bound must be positive: the bound `0` is met by the empty side, but it is malformed. -/
example : MaxDirectedCutFeasible ((2, [(0, 1)], 0) : MaxDirectedCutInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], 0) : MaxDirectedCutInstance) :=
  ⟨⟨∅, Nat.zero_le _⟩, by unfold WellFormed; decide⟩

/-- A loop is malformed. -/
example : ¬ WellFormed ((1, [(0, 0)], 1) : MaxDirectedCutInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : maxDirectedCutDec [true] = false := by
  have h : bitDecode (α := MaxDirectedCutInstance) [true] = none := rfl
  simp [maxDirectedCutDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaxDirectedCut
