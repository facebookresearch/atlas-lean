/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.StablePathsSubWheels
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MathlibExtTest.GameTheory.StablePathsSubWheels

open SimpleGraph MathlibExt.GameTheory.StablePaths MathlibExt.GameTheory.StablePaths.DisputeWheel

noncomputable section

-- The complete graph on `Fin 4`, with destination `0`: every simple path is permitted, ranked by
-- length first, then by next hop, so longer paths are preferred.
private abbrev complete : SimpleGraph (Fin 4) := ⊤

private theorem edge {u v : Fin 4} (h : u ≠ v) : complete.Adj u v := h

private def score {u : Fin 4} (p : complete.Walk u 0) : ℕ := 4 * p.length + p.snd.val

private theorem allSimple_exists :
    ∃ I : Instance complete 0, (∀ u p, p ∈ I.permitted u ↔ p.IsPath) ∧
      ∀ u (p : {p // p ∈ I.permitted u}), I.rank p = score p.val := by
  refine ⟨{ permitted := fun _ ↦ {p | p.IsPath}
            isPath_of_mem := fun h ↦ h
            nil_mem := Walk.IsPath.nil
            rank := fun p ↦ score p.val
            rank_pos := ?_
            rank_nil := rfl
            rank_ne_of_snd_ne := ?_ }, fun _ _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩
  · intro u p hu
    have hn : p.val.length ≠ 0 := fun h ↦ hu (Walk.eq_of_length_eq_zero h)
    unfold score
    omega
  · intro u p q _ h heq
    apply h
    apply Fin.ext
    have hp := p.val.snd.isLt
    have hq := q.val.snd.isLt
    unfold score at heq
    omega

private def allSimple : Instance complete 0 := allSimple_exists.choose

private theorem allSimple_permitted {u : Fin 4} (p : complete.Walk u 0) :
    p ∈ allSimple.permitted u ↔ p.IsPath := allSimple_exists.choose_spec.1 u p

private theorem allSimple_rank {u : Fin 4} (p : {p // p ∈ allSimple.permitted u}) :
    allSimple.rank p = score p.val := allSimple_exists.choose_spec.2 u p

-- A wheel on the pivots 1, 2, 3, with the direct edges to 0 as spokes and the edges
-- 1-2, 2-3, 3-1 as rims.
private def triPivot : Fin 3 → Fin 4 := ![1, 2, 3]

private def triRim (i : Fin 3) : complete.Walk (triPivot i) (triPivot (i + 1)) :=
  (edge (by fin_cases i <;> decide)).toWalk

private def triSpoke (i : Fin 3) : complete.Walk (triPivot i) 0 :=
  (edge (by fin_cases i <;> decide)).toWalk

private def triWheel : DisputeWheel allSimple 3 where
  pivot := triPivot
  rim := triRim
  spoke i := ⟨triSpoke i, (allSimple_permitted _).mpr
    (Walk.IsPath.mk' (by fin_cases i <;> decide))⟩
  rim_pos i := by fin_cases i <;> decide
  splice_mem i := (allSimple_permitted _).mpr (Walk.IsPath.mk' (by fin_cases i <;> decide))
  rank_le i := by
    rw [allSimple_rank, allSimple_rank]
    fin_cases i <;> decide

-- At the pivot 1, the detour along two rims, 1-2-3-0, is a permitted path.
private theorem triDetour_mem :
    ((triWheel.rim 0).append (triWheel.rim (0 + 1))).append (triWheel.spoke (0 + 1 + 1)).val ∈
      allSimple.permitted (triWheel.pivot 0) :=
  (allSimple_permitted _).mpr (Walk.IsPath.mk' (by decide))

private theorem triDetour_rank :
    allSimple.rank (triWheel.spoke 0) ≤ allSimple.rank ⟨_, triDetour_mem⟩ := by
  rw [allSimple_rank, allSimple_rank]
  decide

/-- The detour 1-2-3-0 is preferred to 1-2-0, so the wheel is not minimal. -/
example : ¬ triWheel.IsMinimal := by
  intro h
  have h0 := h 0 triDetour_mem
  rw [allSimple_rank, allSimple_rank] at h0
  revert h0
  decide

/-- Suppressing the pivot 2 leaves the pivots 3 and 1, in that order. -/
example : (triWheel.suppress 0 triDetour_mem triDetour_rank).pivot 0 = 3 ∧
    (triWheel.suppress 0 triDetour_mem triDetour_rank).pivot 1 = 1 := by
  constructor <;> rfl

/-- The joined rim, from 1 through 2 to 3, has two edges. -/
example : ((triWheel.suppress 0 triDetour_mem triDetour_rank).rim 1).length = 2 := by
  simp [DisputeWheel.suppress, suppressRim, triWheel, triRim, Walk.length_copy]

/-- The suppression is a sub-wheel, and a minimal one, as it has size two. -/
example : triWheel.IsSubWheel (triWheel.suppress 0 triDetour_mem triDetour_rank) ∧
    (triWheel.suppress 0 triDetour_mem triDetour_rank).IsMinimal :=
  ⟨IsSubWheel.single _ _ _ _, isMinimal_of_two _⟩

/-- The lemma, for this wheel. -/
example : ∃ (k' : ℕ) (_ : NeZero k') (W' : DisputeWheel allSimple k'),
    triWheel.IsSubWheel W' ∧ W'.IsMinimal :=
  exists_isSubWheel_isMinimal triWheel

end

end MathlibExtTest.GameTheory.StablePathsSubWheels
