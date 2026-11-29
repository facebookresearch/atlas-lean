/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.FluidDynamics.Hydraulics.PipeNetwork
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Series pipe-flow equations and branch dissipation

## i. Overview

In the finite pipe-flow equations, a branch with nonnegative resistance
has nonnegative dissipation. Along the path with arcs from `i.castSucc`
to `i.succ`, terminal net inflows `-Q` and `Q` and zero interior net inflow
force every branch flow to equal `Q`. The signed head differences telescope,
so its overall drop is governed by the sum of the resistances, with no sign
assumption on those resistances. The empty path has coincident terminals.

## ii. Key results

- `FluidDynamics.Hydraulics.PipeNetwork.pipeFlowEquations_branch_dissipation_nonneg`:
  nonnegative flow times drop on each nonnegative-resistance branch.
- `FluidDynamics.Hydraulics.PipeNetwork.pipeFlowEquations_series`:
  equal flow and total drop in a finite series path.

## iii. Table of contents

- A. Branch dissipation
- B. Series continuity and head drop

## iv. References

- `PhyslibExt.FluidDynamics.Hydraulics.PipeNetwork` for the signed pipe-flow
  equations and branch head drop.
- `MathlibExt.Combinatorics.Graph.ArcNetwork` for the incidence balance.
-/

namespace FluidDynamics.Hydraulics.PipeNetwork

open MathlibExt.Combinatorics.Graph.ArcNetwork

/-! ## A. Branch dissipation -/

/-- **Nonnegative branch dissipation.** In a finite solution of the pipe-flow
 equations, a branch with nonnegative resistance has a nonnegative product of
 its signed flow and its tail-minus-head potential difference. Other branch
 resistances are unrestricted. -/
public theorem pipeFlowEquations_branch_dissipation_nonneg {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {tail head : E → V} {R q : E → ℝ} {b h : V → ℝ}
    (hp : IsPipeFlowEquations tail head R q b h) (e : E) (hR : 0 ≤ R e) :
    0 ≤ q e * (h (tail e) - h (head e)) := by
  rw [pipeFlowEquations_head_drop hp e]
  calc
    0 ≤ R e * (q e) ^ 2 * |q e| := mul_nonneg (mul_nonneg hR (sq_nonneg _)) (abs_nonneg _)
    _ = q e * (R e * q e * |q e|) := by ring

/-! ## B. Series continuity and head drop -/

/-- **Series pipe flow and total drop.** Let `n` pipes be oriented along the
path `i.castSucc → i.succ` on `Fin (n + 1)`. Suppose the pipe-flow equations
hold with net inflow `-Q` at `0`, `Q` at `Fin.last n`, and zero elsewhere
(the two terms cancel when `n = 0`). Then every signed branch flow is `Q`,
and the potential at `0` minus that at `Fin.last n` is `(∑ i, R i) * Q * |Q|`.
This is zero for the empty path. No sign condition on resistances is needed. -/
public theorem pipeFlowEquations_series {n : ℕ} {R q : Fin n → ℝ} {h : Fin (n + 1) → ℝ}
    {Q : ℝ} (hp : IsPipeFlowEquations Fin.castSucc Fin.succ R q
      (fun v => (if v = Fin.last n then Q else 0) - (if v = 0 then Q else 0)) h) :
    (∀ i, q i = Q) ∧ h 0 - h (Fin.last n) = (∑ i, R i) * Q * |Q| := by
  have hb (v : Fin (n + 1)) :
      (∑ i, if i.succ = v then q i else 0) - (∑ i, if i.castSucc = v then q i else 0) =
        (if v = Fin.last n then Q else 0) - (if v = 0 then Q else 0) := by
    have hv := congrFun hp.1 v
    simpa only [incidence_mulVec, Finset.sum_filter] using hv
  have hq : ∀ i, q i = Q := by
    cases n with
    | zero => exact fun i => Fin.elim0 i
    | succ n =>
      intro i
      induction i using Fin.induction with
      | zero =>
        have h0 := hb 0
        have hout (j : Fin (n + 1)) : j.castSucc = 0 ↔ j = 0 := by
          rw [← Fin.castSucc_zero, Fin.castSucc_inj]
        have hlast : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := fun heq =>
          Nat.succ_ne_zero n (congrArg Fin.val heq).symm
        simpa [hout, hlast] using h0
      | succ j ih =>
        have hstep := hb j.succ.castSucc
        have hin (k : Fin (n + 1)) : k.succ = j.succ.castSucc ↔ k = j.castSucc := by
          rw [← Fin.succ_castSucc, Fin.succ_inj]
        have hz : j.succ.castSucc ≠ 0 := by
          rw [← Fin.succ_castSucc]
          exact Fin.succ_ne_zero _
        have hdiff : q j.castSucc - q j.succ = 0 := by
          simpa only [hin, Fin.castSucc_inj, Fintype.sum_ite_eq', Fin.castSucc_ne_last,
            hz, ite_false, sub_self] using hstep
        exact (sub_eq_zero.mp hdiff).symm.trans ih
  refine ⟨hq, ?_⟩
  have htel : h 0 - h (Fin.last n) = ∑ i : Fin n, (h i.castSucc - h i.succ) := by
    rw [Finset.sum_sub_distrib]
    have ha := Fin.sum_univ_castSucc h
    have hc := Fin.sum_univ_succ h
    linarith only [ha, hc]
  rw [htel, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by rw [pipeFlowEquations_head_drop hp i, hq i])

end FluidDynamics.Hydraulics.PipeNetwork
