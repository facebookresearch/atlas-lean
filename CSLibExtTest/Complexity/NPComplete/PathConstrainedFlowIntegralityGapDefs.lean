/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PathConstrainedFlowIntegralityGapDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.PathConstrainedFlowIntegralityGap

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PathConstrainedNetworkFlow
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (IsFeasibleFlow)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PathConstrainedFlowIntegralityGapInstance) :
    pathConstrainedFlowIntegralityGapDec (bitEncode i) = true ↔
      WellFormed i ∧ NoIntegralityGapFeasible i := by
  simp [pathConstrainedFlowIntegralityGapDec, bitDecode_bitEncode]

/-- The arc `0 → 1` of capacity `1` with the one path `0, 1`. -/
private abbrev edge : PathConstrainedFlowIntegralityGapInstance := (2, [(0, 1, 1)], 0, 1, [[0, 1]])

/-- The parent instance asks for one unit of flow. -/
example : toParent edge = (2, [(0, 1, 1)], 0, 1, [[0, 1]], 1) := rfl

/-- On the one-arc network the amount on the path flows on `0 → 1` and nowhere else. -/
private theorem pathFlow_edge {α : Type*} [AddCommMonoid α] (g : ℕ → α) (u v : ℕ) :
    pathFlow (toParent edge) g u v = if u = 0 ∧ v = 1 then g 0 else 0 := by
  simp [pathFlow, Finset.sum_filter, toParent]

/-- On the one-arc network the integral flow of one unit is optimal among all fractional ones:
no fractional flow exceeds the capacity `1` of the only arc. Accepted. -/
example : pathConstrainedFlowIntegralityGapDec (bitEncode edge) = true := by
  have hw : WellFormed edge :=
    ⟨by decide, by decide, by decide, by decide, by decide,
      by simp only [toParent, List.mem_singleton, forall_eq]; exact ⟨by decide, 0, 1, by
        simp [DirectedTwoDisjointConnectingPaths.IsDirectedPath, arcs]⟩, by decide⟩
  have hf : NoIntegralityGapFeasible edge := by
    refine ⟨show 0 < 2 by decide, show 1 < 2 by decide, fun _ => 1,
      ⟨fun _ _ => Nat.cast_nonneg _, fun u v => ?_, fun v hs ht => ?_⟩, fun q hq hfl => ?_⟩
    · show ((pathFlow (toParent edge) (fun _ => 1) u v : ℕ) : ℝ) ≤
        (capacity (toParent edge) u v : ℝ)
      rw [pathFlow_edge]
      fin_cases u <;> fin_cases v <;> simp [capacity, toParent]
    · exfalso
      fin_cases v
      · exact hs rfl
      · exact ht rfl
    · have h01 := hfl.2.1 ⟨0, by decide⟩ ⟨1, by decide⟩
      simp only [pathFlow_edge] at h01
      simp [capacity, toParent] at h01
      simp [pathFlow_edge]
      exact_mod_cast h01
  simp [pathConstrainedFlowIntegralityGapDec, bitDecode_bitEncode, hw, hf]

/-- Three paths from `0` to `5`, each pair sharing one arc of capacity `1`: the arcs `0 → 1`,
`2 → 3` and `4 → 5`; the other arcs have capacity `2`. -/
private abbrev gadget : PathConstrainedFlowIntegralityGapInstance :=
  (6, [(0, 1, 1), (2, 3, 1), (4, 5, 1), (1, 2, 2), (0, 2, 2), (3, 4, 2), (3, 5, 2), (1, 4, 2)],
    0, 5, [[0, 1, 2, 3, 5], [0, 2, 3, 4, 5], [0, 1, 4, 5]])

/-- The capacities of the gadget, read from its arc list. -/
private theorem capacity_gadget (u v : Fin 6) : capacity (toParent gadget) u v =
    if ((u : ℕ), (v : ℕ)) ∈ [(0, 1), (2, 3), (4, 5)] then 1
    else if ((u : ℕ), (v : ℕ)) ∈ [(1, 2), (0, 2), (3, 4), (3, 5), (1, 4)] then 2 else 0 := by
  revert u v
  decide

/-- The flow on a pair of vertices adds the amounts of the paths through it. -/
private theorem pathFlow_gadget {α : Type*} [AddCommMonoid α] (g : ℕ → α) (u v : ℕ) :
    pathFlow (toParent gadget) g u v =
      (if (u, v) ∈ [(0, 1), (1, 2), (2, 3), (3, 5)] then g 0 else 0) +
      (if (u, v) ∈ [(0, 2), (2, 3), (3, 4), (4, 5)] then g 1 else 0) +
      (if (u, v) ∈ [(0, 1), (1, 4), (4, 5)] then g 2 else 0) := by
  rw [pathFlow, Finset.sum_filter, show (toParent gadget).2.2.2.2.1.length = 3 from rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rfl

/-- Every vertex of the gadget is one of its six vertices. -/
private theorem sum_six (f : Fin 6 → ℝ) : ∑ v, f v = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ]
  ring

/-- Half a unit on each path is a feasible fractional flow of value `3/2`, while two units on
any arc of capacity `1` are impossible, so an integral flow carries at most one unit. The gadget
is well formed and has an integrality gap: rejected. -/
example : WellFormed gadget ∧
    pathConstrainedFlowIntegralityGapDec (bitEncode gadget) = false := by
  have hw : WellFormed gadget := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, by decide⟩
    simp only [toParent, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by decide, 0, 5, ?_⟩, ⟨by decide, 0, 5, ?_⟩, ⟨by decide, 0, 5, ?_⟩⟩ <;>
      simp [DirectedTwoDisjointConnectingPaths.IsDirectedPath, arcs]
  have h : ¬ NoIntegralityGapFeasible gadget := by
    rintro ⟨hs, ht, g, ⟨-, hcap, -⟩, hmax⟩
    have hA := hcap 0 1
    have hB := hcap 2 3
    have hC := hcap 4 5
    simp only [capacity_gadget] at hA hB hC
    simp [pathFlow_gadget] at hA hB hC
    have hA' : g 0 + g 2 ≤ 1 := by exact_mod_cast hA
    have hB' : g 0 + g 1 ≤ 1 := by exact_mod_cast hB
    have hC' : g 1 + g 2 ≤ 1 := by exact_mod_cast hC
    have hq := hmax (fun _ => 1 / 2) (fun _ => by norm_num) ⟨fun u v => ?_, fun u v => ?_,
      fun v hvs hvt => ?_⟩
    · rw [sum_six, sum_six, sum_six, sum_six] at hq
      simp [pathFlow_gadget] at hq
      norm_num at hq
      have hsum : g 0 + g 1 + g 2 ≤ 1 := by omega
      have : (g 0 : ℝ) + g 1 + g 2 ≤ 1 := by exact_mod_cast hsum
      linarith
    · simp only [pathFlow_gadget]
      positivity
    · beta_reduce
      rw [capacity_gadget]
      fin_cases u <;> fin_cases v <;> norm_num [pathFlow_gadget]
    · beta_reduce
      rw [sum_six, sum_six]
      fin_cases v
      · exact absurd rfl hvs
      all_goals first
        | exact absurd rfl hvt
        | norm_num [pathFlow_gadget]
  exact ⟨hw, by simp [pathConstrainedFlowIntegralityGapDec, bitDecode_bitEncode, h]⟩

/-- Paths must follow the arcs: the path `1, 0` runs against the arc `0 → 1`, so it is
malformed. -/
example :
    ¬ WellFormed ((2, [(0, 1, 1)], 0, 1, [[1,
        0]]) : PathConstrainedFlowIntegralityGapInstance) := by
  rintro ⟨-, -, -, -, -, hp, -⟩
  obtain ⟨-, a, b, -, -, -, hc⟩ := hp [1, 0] (by simp [toParent])
  simp [arcs, toParent] at hc

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : pathConstrainedFlowIntegralityGapDec [true] = false := by
  have h : bitDecode (α := PathConstrainedFlowIntegralityGapInstance) [true] = none := rfl
  simp [pathConstrainedFlowIntegralityGapDec, h]

end MetaMathlibExt.Complexity.NPComplete.PathConstrainedFlowIntegralityGap
