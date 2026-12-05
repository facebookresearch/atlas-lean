/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PrecoloringExtensionIntervalGraphsDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.PrecoloringExtensionIntervalGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PrecoloringExtension (PrecoloringExtensionInstance)
open MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion (IsIntervalGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PrecoloringExtensionInstance) :
    precoloringExtensionIntervalGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ PrecoloringExtension.PrecoloringExtensionFeasible i := by
  simp [precoloringExtensionIntervalGraphsDec, bitDecode_bitEncode]

/-- The path `0 - 1 - 2` is an interval graph: `[0, 1]`, `[1, 2]`, `[2, 3]`. -/
private theorem path_isInterval :
    IsIntervalGraph (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]) := by
  refine ⟨fun v => (v : ℝ), fun v => (v : ℝ) + 1, fun v => by linarith, fun u v huv => ?_⟩
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, Set.Icc_inter_Icc,
    Set.nonempty_Icc]
  fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | norm_num

/-- The 4-cycle `0 - 1 - 2 - 3 - 0` is not an interval graph: if the interval of `0` ends
before that of `2` starts, the intervals of `1` and `3` both cover the end of `0`'s interval,
so `1` and `3` would be adjacent. -/
private theorem c4_not_isInterval :
    ¬ IsIntervalGraph (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (1, 2), (2, 3), (0, 3)]) := by
  rintro ⟨l, r, hlr, h⟩
  have E : ∀ u v : Fin 4, u ≠ v →
      (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (1, 2), (2, 3), (0, 3)]).Adj u v →
        max (l u) (l v) ≤ min (r u) (r v) := fun u v huv ha => by
    have := (h u v huv).1 ha
    rwa [Set.Icc_inter_Icc, Set.nonempty_Icc] at this
  have N : ∀ u v : Fin 4, u ≠ v →
      ¬ (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (1, 2), (2, 3), (0, 3)]).Adj u v →
        min (r u) (r v) < max (l u) (l v) := fun u v huv ha => by
    rw [h u v huv, Set.Icc_inter_Icc, Set.nonempty_Icc] at ha
    exact lt_of_not_ge ha
  have adj : ∀ u v : Fin 4,
      (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (1, 2), (2, 3), (0, 3)]).Adj u v ↔
        u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)] ∨
          ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)]) :=
    fun u v => SimpleGraph.fromRel_adj _ _ _
  have e01 := E 0 1 (by decide) ((adj 0 1).2 (by decide))
  have e12 := E 1 2 (by decide) ((adj 1 2).2 (by decide))
  have e23 := E 2 3 (by decide) ((adj 2 3).2 (by decide))
  have e30 := E 3 0 (by decide) ((adj 3 0).2 (by decide))
  have n02 := N 0 2 (by decide) (fun ha => absurd ((adj 0 2).1 ha) (by decide))
  have n13 := N 1 3 (by decide) (fun ha => absurd ((adj 1 3).1 ha) (by decide))
  simp only [max_le_iff, le_min_iff, min_lt_iff, lt_max_iff] at e01 e12 e23 e30 n02 n13
  have := hlr 0; have := hlr 1; have := hlr 2; have := hlr 3
  rcases n02 with (h | h) | (h | h) <;> rcases n13 with (h' | h') | (h' | h') <;> linarith

/-- The path with vertex `0` precolored `0` and two colors is a well-formed interval instance,
extended by `0, 1, 0`: accepted. -/
example : precoloringExtensionIntervalGraphsDec
    (bitEncode ((3, [(0, 1), (1, 2)], [1, 0, 0], 2) : PrecoloringExtensionInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2)], [1, 0, 0], 2) : PrecoloringExtensionInstance) :=
    ⟨by unfold PrecoloringExtension.WellFormed; decide, path_isInterval, by decide, by decide,
      by decide⟩
  have hf : PrecoloringExtension.PrecoloringExtensionFeasible
      ((3, [(0, 1), (1, 2)], [1, 0, 0], 2) : PrecoloringExtensionInstance) :=
    ⟨[0, 1, 0], by decide⟩
  simp [precoloringExtensionIntervalGraphsDec, bitDecode_bitEncode, hw, hf]

/-- With its ends precolored `0` and `1` and two colors, the path is a well-formed interval
instance whose middle vertex has no color left: rejected. -/
example : precoloringExtensionIntervalGraphsDec
    (bitEncode ((3, [(0, 1), (1, 2)], [1, 0, 2], 2) : PrecoloringExtensionInstance)) =
      false := by
  have hw : WellFormed ((3, [(0, 1), (1, 2)], [1, 0, 2], 2) : PrecoloringExtensionInstance) :=
    ⟨by unfold PrecoloringExtension.WellFormed; decide, path_isInterval, by decide, by decide,
      by decide⟩
  have hf : ¬ PrecoloringExtension.PrecoloringExtensionFeasible
      ((3, [(0, 1), (1, 2)], [1, 0, 2], 2) : PrecoloringExtensionInstance) := by
    rintro ⟨χ, -, hk, hp, he⟩
    have h0 := hp 0 (by decide) (by decide)
    have h2 := hp 2 (by decide) (by decide)
    have h1 := hk 1 (by decide)
    have e01 := he (0, 1) (by simp)
    have e12 := he (1, 2) (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h2 h1 e01 e12
    omega
  simp [precoloringExtensionIntervalGraphsDec, bitDecode_bitEncode, hf]

/-- The uncolored 4-cycle is 2-colorable, but it is not an interval graph: rejected. -/
example : PrecoloringExtension.PrecoloringExtensionFeasible
      ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], [0, 0, 0, 0], 2) : PrecoloringExtensionInstance) ∧
    precoloringExtensionIntervalGraphsDec (bitEncode
      ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], [0, 0, 0, 0], 2) : PrecoloringExtensionInstance)) =
      false := by
  have hw : ¬ WellFormed
      ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], [0, 0, 0, 0], 2) : PrecoloringExtensionInstance) :=
    fun h => c4_not_isInterval h.2.1
  exact ⟨⟨[0, 1, 0, 1], by decide⟩,
    by simp [precoloringExtensionIntervalGraphsDec, bitDecode_bitEncode, hw]⟩

/-- With no vertices every coloring condition holds, but `K = 0` is malformed. -/
example : PrecoloringExtension.PrecoloringExtensionFeasible
      ((0, [], [], 0) : PrecoloringExtensionInstance) ∧
    precoloringExtensionIntervalGraphsDec
      (bitEncode ((0, [], [], 0) : PrecoloringExtensionInstance)) = false := by
  have hw : ¬ WellFormed ((0, [], [], 0) : PrecoloringExtensionInstance) := fun h =>
    absurd h.2.2.1 (by decide)
  exact ⟨⟨[], by decide⟩, by simp [precoloringExtensionIntervalGraphsDec, bitDecode_bitEncode, hw]⟩

/-- A precolor above `K` (entry `3`, color `2`, with two colors) is malformed. -/
example : ¬ WellFormed ((1, [], [3], 2) : PrecoloringExtensionInstance) := fun h =>
  absurd (h.2.2.2.1 0 (by decide)) (by decide)

/-- An edge joining two vertices with the same precolor is malformed. -/
example : ¬ WellFormed ((2, [(0, 1)], [1, 1], 2) : PrecoloringExtensionInstance) := fun h =>
  absurd (h.2.2.2.2 (0, 1) (by simp) (by decide)) (by decide)

/-- The same edge with different precolors satisfies that condition. -/
example : ∀ e ∈ ([(0, 1)] : List (ℕ × ℕ)),
    ([1, 2] : List ℕ).getD e.1 0 ≠ 0 →
      ([1, 2] : List ℕ).getD e.1 0 ≠ ([1, 2] : List ℕ).getD e.2 0 := by
  decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : precoloringExtensionIntervalGraphsDec [true] = false := by
  have h : bitDecode (α := PrecoloringExtensionInstance) [true] = none := rfl
  simp [precoloringExtensionIntervalGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.PrecoloringExtensionIntervalGraphs
