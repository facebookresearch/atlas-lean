/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.KChinesePostmanDefs

namespace MetaMathlibExt.Complexity.NPComplete.KChinesePostman

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open ChinesePostmanMixedGraphs (ChinesePostmanMixedGraphsInstance Step stepEnds stepLength)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : KChinesePostmanInstance) :
    kChinesePostmanDec (bitEncode i) = true ↔ WellFormed i ∧ KChinesePostmanFeasible i := by
  simp [kChinesePostmanDec, bitDecode_bitEncode]

/-- The edge `0 - 1` of length `1`, depot `q`, `k` cycles and bound `B`. -/
private abbrev edge (q k B : ℕ) : KChinesePostmanInstance := (2, [(0, 1, 1)], q, k, B)

/-- A step along an undirected edge goes forwards or backwards. -/
example : stepEnds (mixed (edge 0 1 2)) (false, 0, true) = (0, 1) ∧
    stepEnds (mixed (edge 0 1 2)) (false, 0, false) = (1, 0) := by decide

/-- Out along the edge and back: a closed walk from the depot `0` of length `2`. -/
private theorem edge_cycle : IsCycleFrom (edge 0 1 2) [(false, 0, true), (false, 0, false)] := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  simp [stepEnds, mixed]

/-- One cycle of length `2` covers the edge: accepted with bound `2`. -/
example : kChinesePostmanDec (bitEncode (edge 0 1 2)) = true := by
  have hw : WellFormed (edge 0 1 2) := by unfold WellFormed; decide
  have hf : KChinesePostmanFeasible (edge 0 1 2) :=
    ⟨[[(false, 0, true), (false, 0, false)]], rfl, by
      simp only [List.mem_singleton, forall_eq]
      exact ⟨edge_cycle, by decide⟩, fun j hj => ⟨_, List.mem_singleton_self _, (false, 0, true),
        by simp, by change j < 1 at hj; change 0 = j; omega⟩⟩
  simp [kChinesePostmanDec, bitDecode_bitEncode, hw, hf]

/-- A closed walk that uses the only edge needs two steps, of total length `2`: the well-formed
bound `1` is rejected. -/
example : WellFormed (edge 0 1 1) ∧ kChinesePostmanDec (bitEncode (edge 0 1 1)) = false := by
  have h : ¬ KChinesePostmanFeasible (edge 0 1 1) := by
    rintro ⟨cycles, -, hcyc, hcover⟩
    obtain ⟨w, hw, st, hst, -⟩ := hcover 0 (by decide)
    obtain ⟨⟨hall, -, hhead, hlast⟩, hsum⟩ := hcyc w hw
    have hone : ∀ s ∈ w, stepLength (mixed (edge 0 1 1)) s = 1 := by
      intro s hs
      obtain ⟨h1, h2⟩ := hall s hs
      obtain ⟨b, i, c⟩ := s
      simp only at h1 h2
      subst h1
      obtain rfl : i = 0 := by simp at h2; omega
      rfl
    rw [List.map_congr_left hone, List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at hsum
    obtain ⟨a, rfl⟩ : ∃ a, w = [a] := by
      rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩
      · simp at hst
      · exact ⟨a, rfl⟩
      · simp at hsum
    have h1 := hhead a rfl
    have h2 := hlast a rfl
    obtain ⟨hb, hi⟩ := hall a (List.mem_singleton_self _)
    obtain ⟨b, i, c⟩ := a
    simp only at hb hi
    subst hb
    obtain rfl : i = 0 := by simp at hi; omega
    revert h1 h2
    cases c <;> decide
  exact ⟨by unfold WellFormed; decide, by simp [kChinesePostmanDec, bitDecode_bitEncode, h]⟩

/-- Cycles start at the depot: with depot `0`, the edge `1 - 2` cannot be covered, since every
step of it starts at `1` or `2`. -/
example : WellFormed ((3, [(1, 2, 1)], 0, 1, 5) : KChinesePostmanInstance) ∧
    ¬ KChinesePostmanFeasible ((3, [(1, 2, 1)], 0, 1, 5) : KChinesePostmanInstance) := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  rintro ⟨cycles, -, hcyc, hcover⟩
  obtain ⟨w, hw, st, hst, -⟩ := hcover 0 (by decide)
  obtain ⟨⟨hall, -, hhead, -⟩, -⟩ := hcyc w hw
  obtain ⟨a, w', rfl⟩ : ∃ a w', w = a :: w' := by
    rcases w with _ | ⟨a, w'⟩
    · simp at hst
    · exact ⟨a, w', rfl⟩
  have h1 := hhead a rfl
  obtain ⟨hb, hi⟩ := hall a List.mem_cons_self
  obtain ⟨b, i, c⟩ := a
  simp only at hb hi
  subst hb
  obtain rfl : i = 0 := by simp at hi; omega
  revert h1
  cases c <;> decide

/-- The bound must be positive: with no edges one empty cycle suffices, but `B = 0` is
malformed. -/
example : KChinesePostmanFeasible ((1, [], 0, 1, 0) : KChinesePostmanInstance) ∧
    ¬ WellFormed ((1, [], 0, 1, 0) : KChinesePostmanInstance) :=
  ⟨⟨[[]], rfl, by simp [IsCycleFrom], fun j hj => absurd hj (by simp)⟩,
    by unfold WellFormed; decide⟩

/-- The number of cycles must be positive. -/
example : ¬ WellFormed (edge 0 0 2) := by unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : kChinesePostmanDec [true] = false := by
  have h : bitDecode (α := KChinesePostmanInstance) [true] = none := rfl
  simp [kChinesePostmanDec, h]

end MetaMathlibExt.Complexity.NPComplete.KChinesePostman
