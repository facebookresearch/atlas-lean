/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import CSLibExt.Algorithms.Lean.Online.KServerLowerBound
import Mathlib.Tactic

@[expose] public section

namespace CslibTest

#check Cslib.Algorithms.Lean.Online.KServer.uniform
#check Cslib.Algorithms.Lean.Online.KServer.uniform_d
#check Cslib.Algorithms.Lean.Online.KServer.matchDist_ge_one_of_not_cover
#check Cslib.Algorithms.Lean.Online.KServer.pagerOf
#check Cslib.Algorithms.Lean.Online.KServer.pagerOf_misses_le_algCost
#check Cslib.Algorithms.Lean.Online.KServer.additiveLowerBound_uniform_of_optCost_le_misses
#check Cslib.Algorithms.Lean.Online.KServer.matchDist_update_uniform
#check Cslib.Algorithms.Lean.Online.KServer.exists_step_of_Tr
#check Cslib.Algorithms.Lean.Online.KServer.exists_trace_of_MTr
#check Cslib.Algorithms.Lean.Online.KServer.optCost_uniform_le_furthest
#check Cslib.Algorithms.Lean.Online.KServer.additiveLowerBound_uniform

example : (Cslib.Algorithms.Lean.Online.KServer.uniform 3).d 0 1 = (1 : ℚ) := by decide

open Cslib.Algorithms.Lean.Online.KServer
open Cslib.Algorithms.Lean.Online.CompetitiveFramework
open Cslib.Algorithms.Lean.OfflineCaching

/-- With one server, the matching distance is the distance of the single server. -/
private theorem matchDist_fin_one {P : Type*} (M : RatMetric P) (A B : Fin 1 → P) :
    RatMetric.matchDist M A B = M.d (A 0) (B 0) := by
  apply le_antisymm
  · simpa [Fin.sum_univ_one] using RatMetric.matchDist_le M A B 1
  · unfold RatMetric.matchDist
    apply Finset.le_inf'
    intro π _
    have hπ : π = 1 := Equiv.ext fun i => Subsingleton.elim _ _
    simp [hπ]

/-- A legal miss from the empty cache (capacity 1, page 0) whose mirrored server
move costs 0: the server already sits at 0. The trace cost is below the miss
count, so `exists_step_of_Tr` and `exists_trace_of_MTr` give only an upper
bound. -/
example : (cacheLTS 1).Tr ([] : List (Fin 2)) (.miss 0 none) [0] ∧
    RatMetric.traceCost (uniform 2) (fun _ : Fin 1 => (0 : Fin 2))
      [(0, fun _ => 0)] = 0 ∧
    misses [CacheEvent.miss (0 : Fin 2) none] = 1 := by
  refine ⟨?_, ?_, rfl⟩
  · change (0 : Fin 2) ∉ ([] : List (Fin 2)) ∧
      ((1 = 0 ∧ ([] : List (Fin 2)) = [] ∧ [(0 : Fin 2)] = []) ∨
        (([] : List (Fin 2)).length < 1 ∧ [(0 : Fin 2)].Perm [0]))
    exact ⟨by simp, Or.inr ⟨by simp, List.Perm.refl _⟩⟩
  · simp [RatMetric.traceCost, RatMetric.matchDist_self]

/-- One server that always moves to the latest request (staying at 0 before any
request). -/
private def follow : Strategy (Fin 2) (Fin 1 → Fin 2) := fun q _ => q.getLastD 0

private theorem follow_feasible :
    StrategyFeasible ((uniform 2).kServer (fun _ : Fin 1 => (0 : Fin 2))) follow := by
  have gen : ∀ (past σ : List (Fin 2)), ∀ p ∈ runFrom follow past σ, p.2 0 = p.1 := by
    intro past σ
    induction σ generalizing past with
    | nil => simp [runFrom]
    | cons r σ ih =>
      intro p hp
      simp only [runFrom, List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp [follow]
      · exact ih _ p hp
  intro σ _ p hp
  exact ⟨0, gen [] σ p hp⟩

/-- The paging bridge on the request list `[0, 1, 1]`: the pager induced by the
following server starts with page 0 cached, misses once (on the first 1), and
the server pays 1 for its single move. -/
example : (pagerOf (k := 1) (fun _ => 0) follow).misses [] [0, 1, 1] = 1 ∧
    algCost ((uniform 2).kServer (fun _ : Fin 1 => (0 : Fin 2))) follow [0, 1, 1] = 1 := by
  refine ⟨by decide, ?_⟩
  have hrun : run follow [0, 1, 1]
      = [(0, fun _ => 0), (1, fun _ => 1), (1, fun _ => 1)] := rfl
  change ((RatMetric.traceCost (uniform 2) (fun _ : Fin 1 => (0 : Fin 2))
    (run follow [0, 1, 1]) : ℚ) : ℝ) = 1
  rw [hrun]
  norm_num [RatMetric.traceCost, matchDist_fin_one, uniform_d]

/-- The bridge theorem on the same list, with feasibility proved. -/
example : ((pagerOf (k := 1) (fun _ => 0) follow).misses [] [0, 1, 1] : ℝ)
    ≤ algCost ((uniform 2).kServer (fun _ : Fin 1 => (0 : Fin 2))) follow [0, 1, 1] :=
  pagerOf_misses_le_algCost _ follow follow_feasible _

end CslibTest
