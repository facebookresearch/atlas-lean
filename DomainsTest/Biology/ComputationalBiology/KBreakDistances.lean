/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.KBreakDistances
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for k-break distances
-/

namespace DomainsTest.Biology.ComputationalBiology.KBreakDistances

open Domains.Biology.ComputationalBiology.IntermediateGenomes
open Domains.Biology.ComputationalBiology.KBreakDistances

/-! Two genomes on six extremities: `X` has the adjacencies `{0, 1}`, `{2, 3}`, `{4, 5}` and `Y`
has `{1, 2}`, `{3, 4}`, `{5, 0}`, so their breakpoint graph is one cycle with three black edges.
`W` comes from `X` by the DCJ that cuts `{0, 1}` and `{2, 3}` and joins `{0, 2}` and `{1, 3}`. -/

private def kbX : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]
private def kbY : Fin 6 → Fin 6 := ![5, 2, 1, 4, 3, 0]
private def kbW : Fin 6 → Fin 6 := ![2, 3, 0, 1, 5, 4]

private theorem kbX_involutive : Function.Involutive kbX := by
  unfold Function.Involutive; decide

private theorem kbY_involutive : Function.Involutive kbY := by
  unfold Function.Involutive; decide

private theorem kbX_ne : ∀ v, kbX v ≠ v := by decide

/-! `Y` comes from `X` by a complete `3`-break: it cuts all three adjacencies of `X`. -/

example : numBreaks kbX kbY = 3 := by decide

private theorem kbX_kbY : IsKBreak 3 kbX kbY :=
  (isKBreak_iff kbX_involutive).2 ⟨kbY_involutive, by decide, by decide, by decide⟩

/-! It is no `2`-break, which changes the partners of at most four extremities. -/

example : ¬ IsKBreak 2 kbX kbY := fun h => by
  have := h.card_changed_le
  revert this
  decide

/-! A DCJ is a `2`-break with two breaks, and so also a `3`-break. -/

private theorem kbX_kbW : IsDCJ kbX kbW :=
  ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩

example : IsKBreak 2 kbX kbW := (isKBreak_two_iff kbX_involutive kbX_ne).2 kbX_kbW

example : IsKBreak 3 kbX kbW :=
  ((isKBreak_two_iff kbX_involutive kbX_ne).2 kbX_kbW).mono (by norm_num)

example : numBreaks kbX kbW = 2 := by decide

/-! One `3`-break takes `X` to `Y`, so their `3`-break distance is one. -/

example : kBreakDist 3 kbX kbY = 1 := by
  apply le_antisymm
  · exact kBreakDist_le (l := [kbY]) (List.isChain_pair.2 kbX_kbY) rfl
  · refine le_csInf ⟨1, [kbY], List.isChain_pair.2 kbX_kbY, rfl, rfl⟩ ?_
    rintro m ⟨l, -, hl, rfl⟩
    rcases l with _ | ⟨Z, l⟩
    · simp only [List.getLast?_singleton, Option.some.injEq] at hl
      exact absurd (congrFun hl 0) (by decide)
    · simp

/-! The series `X, Y` makes three breaks with one complete `3`-break, and the series `X, W` makes
two breaks with none. -/

example : numBreaksAlong kbX [kbY] = 3 := by decide

example : numCompleteAlong 3 kbX [kbY] = 1 := by decide

example : numBreaksAlong kbX [kbW] = 2 := by decide

example : numCompleteAlong 3 kbX [kbW] = 0 := by decide

/-! Two blocks, `n = 2`: a genome on four extremities has two adjacencies, so no rearrangement cuts
three of them. A `3`-break here cuts at most three adjacencies, so the two genomes `X₄` and `Y₄`
below are one `3`-break apart, as `d_3 = (n - c_odd)/2 = 1` asks: their breakpoint graph is one
cycle with two black edges. -/

private def kbX4 : Fin 4 → Fin 4 := ![1, 0, 3, 2]
private def kbY4 : Fin 4 → Fin 4 := ![3, 2, 1, 0]

private theorem kbX4_kbY4 : IsKBreak 3 kbX4 kbY4 :=
  (isKBreak_iff (by unfold Function.Involutive; decide)).2
    ⟨by unfold Function.Involutive; decide, by decide, by decide, by decide⟩

example : numBreaks kbX4 kbY4 = 2 := by decide

example : kBreakDist 3 kbX4 kbY4 = 1 := by
  apply le_antisymm
  · exact kBreakDist_le (l := [kbY4]) (List.isChain_pair.2 kbX4_kbY4) rfl
  · refine le_csInf ⟨1, [kbY4], List.isChain_pair.2 kbX4_kbY4, rfl, rfl⟩ ?_
    rintro m ⟨l, -, hl, rfl⟩
    rcases l with _ | ⟨Z, l⟩
    · simp only [List.getLast?_singleton, Option.some.injEq] at hl
      exact absurd (congrFun hl 0) (by decide)
    · simp

/-! The breakpoints of `X` and `Y` are the adjacencies of `X` that `Y` lacks. -/

example : s(0, 1) ∈ adjacencies kbX \ adjacencies kbY := by decide

/-! Four breaks placed at two positions reuse a position twice. -/

example : numReuses [1, 2, 1, 1] = 2 := by decide

example : numReuses ([] : List ℕ) = 0 := by decide

end DomainsTest.Biology.ComputationalBiology.KBreakDistances
