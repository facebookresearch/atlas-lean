/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PathConstrainedNetworkFlowUnitDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.PathConstrainedNetworkFlowUnit

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (IsFeasibleFlow)
open MetaMathlibExt.Complexity.NPComplete.PathConstrainedNetworkFlow
  (PathConstrainedNetworkFlowInstance PathConstrainedNetworkFlowFeasible pathFlow capacity arcs)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PathConstrainedNetworkFlowInstance) :
    pathConstrainedNetworkFlowUnitDec (bitEncode i) = true ↔
      WellFormed i ∧ PathConstrainedNetworkFlowFeasible i := by
  simp [pathConstrainedNetworkFlowUnitDec, bitDecode_bitEncode]

/-- The arc `0 → 1` of capacity `c`, source `0`, sink `1`, the one path `0, 1`, and the required
flow `R`. -/
private abbrev edge (c R : ℕ) : PathConstrainedNetworkFlowInstance := (2, [(0, 1, c)], 0, 1, [[0,
    1]], R)

/-- On the one-arc network, the path amount `g 0` flows on `0 → 1` and nothing elsewhere. -/
private theorem pathFlow_edge (c R : ℕ) (g : ℕ → ℕ) (u v : ℕ) :
    pathFlow (edge c R) g u v = if u = 0 ∧ v = 1 then g 0 else 0 := by
  simp [pathFlow, Finset.sum_filter]

/-- The one-arc network satisfies the parent's well-formedness for positive `c` and `R`. -/
private theorem edge_parent (c R : ℕ) (hc : 0 < c) (hR : 0 < R) :
    PathConstrainedNetworkFlow.WellFormed (edge c R) :=
  ⟨show ([(0, 1)] : List (ℕ × ℕ)).Nodup ∧ ∀ a ∈ ([(0, 1)] : List (ℕ × ℕ)), a.1 < 2 ∧ a.2 < 2 ∧
      a.1 ≠ a.2 by decide,
    by simpa using hc, show 0 < 2 by decide, show 1 < 2 by decide, show 0 ≠ 1 by decide,
    by simp only [List.mem_singleton, forall_eq]; exact ⟨by decide, 0, 1, by
      simp [DirectedTwoDisjointConnectingPaths.IsDirectedPath, arcs]⟩, hR⟩

/-- Sending `R ≤ c` units along the path is a feasible flow of value `R`. -/
private theorem edge_feasible (c R : ℕ) (hR : R ≤ c) :
    PathConstrainedNetworkFlowFeasible (edge c R) := by
  refine ⟨show 0 < 2 by decide, show 1 < 2 by decide, fun _ => R,
    ⟨fun _ _ => Nat.cast_nonneg _, fun u v => ?_, fun v hs ht => ?_⟩, ?_⟩
  · show ((pathFlow (edge c R) (fun _ => R) u v : ℕ) : ℝ) ≤ (capacity (edge c R) u v : ℝ)
    rw [pathFlow_edge]
    fin_cases u <;> fin_cases v <;> simp [capacity, hR]
  · exfalso
    fin_cases v
    · exact hs rfl
    · exact ht rfl
  · simp [pathFlow_edge]

/-- With the unit arc and `R = 1`, one unit along the path: accepted. -/
example : pathConstrainedNetworkFlowUnitDec (bitEncode (edge 1 1)) = true := by
  have hw : WellFormed (edge 1 1) := ⟨edge_parent 1 1 one_pos one_pos, by simp⟩
  simp [pathConstrainedNetworkFlowUnitDec, bitDecode_bitEncode, hw, edge_feasible 1 1 le_rfl]

/-- A unit arc carries at most one unit: the well-formed requirement `R = 2` is rejected. -/
example : WellFormed (edge 1 2) ∧
    pathConstrainedNetworkFlowUnitDec (bitEncode (edge 1 2)) = false := by
  have h : ¬ PathConstrainedNetworkFlowFeasible (edge 1 2) := by
    rintro ⟨-, -, g, ⟨-, hcap, -⟩, hval⟩
    have h01 := hcap 0 1
    simp only [pathFlow_edge] at h01
    simp [capacity] at h01
    simp [pathFlow_edge] at hval
    have : 2 ≤ 1 := by exact_mod_cast hval.trans h01
    omega
  exact ⟨⟨edge_parent 1 2 one_pos two_pos, by simp⟩,
    by simp [pathConstrainedNetworkFlowUnitDec, bitDecode_bitEncode, h]⟩

/-- Capacities must be `1`: an arc of capacity `2` carries two units, so `R = 2` is feasible,
but the instance is malformed. -/
example : PathConstrainedNetworkFlowFeasible (edge 2 2) ∧ ¬ WellFormed (edge 2 2) :=
  ⟨edge_feasible 2 2 le_rfl, fun h => absurd (h.2 _ (List.mem_singleton_self _)) (by decide)⟩

/-- The parent's conditions still apply: the required flow must be positive. -/
example : ¬ WellFormed (edge 1 0) := fun h => absurd h.1.2.2.2.2.2.2 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : pathConstrainedNetworkFlowUnitDec [true] = false := by
  have h : bitDecode (α := PathConstrainedNetworkFlowInstance) [true] = none := rfl
  simp [pathConstrainedNetworkFlowUnitDec, h]

end MetaMathlibExt.Complexity.NPComplete.PathConstrainedNetworkFlowUnit
