/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NoWaitFlowShopFixedProcessorsDefs

namespace MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopFixedProcessors

open NoWaitFlowShopScheduling (NoWaitFlowShopSchedulingInstance NoWaitFlowShopSchedulingFeasible
  taskLength)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : NoWaitFlowShopSchedulingInstance) :
    noWaitFlowShopFixedProcessorsDec 1 (bitEncode i) = true ↔
      WellFormed 1 i ∧ NoWaitFlowShopSchedulingFeasible i := by
  simp [noWaitFlowShopFixedProcessorsDec, bitDecode_bitEncode]

/-- One processor and one job of length `p`, and the bound `K`. -/
private abbrev one (p K : ℕ) : NoWaitFlowShopSchedulingInstance := (1, [[p]], K)

/-- The schedule `σ = 0` of one job on one processor meets the bound `K ≥ p`. -/
private theorem one_feasible (p K : ℕ) (h : p ≤ K) :
    NoWaitFlowShopSchedulingFeasible (one p K) := by
  have hj : ∀ x y : Fin (one p K).2.1.length, x = y := fun x y => by
    have h1 := x.isLt
    have h2 := y.isLt
    change (x : ℕ) < 1 at h1
    change (y : ℕ) < 1 at h2
    exact Fin.ext (by omega)
  have hq : ∀ x y : Fin (one p K).1, x = y := fun x y => by
    have h1 := x.isLt
    have h2 := y.isLt
    exact Fin.ext (by dsimp only [one] at h1 h2; omega)
  refine ⟨fun _ _ => 0, ⟨⟨fun q a b _ => hj a b, fun q j k hlt => absurd hlt (lt_irrefl _),
    fun j q q' hne => absurd (hq q q') hne, fun q j => ?_⟩, fun j q q' hs => ?_⟩,
        fun j q q' hs => ?_⟩
  · obtain ⟨j, hjl⟩ := j
    obtain ⟨q, hql⟩ := q
    dsimp only [one] at hjl hql
    simp at hjl
    subst hjl
    have : q = 0 := by omega
    subst this
    simpa [taskLength] using h
  · have := q'.isLt; dsimp only [one] at this; omega
  · have := q'.isLt; dsimp only [one] at this; omega

/-- A job of length `2` cannot finish by `1`. -/
private theorem long_infeasible : ¬ NoWaitFlowShopSchedulingFeasible (one 2 1) := by
  rintro ⟨σ, ⟨⟨-, -, -, hK⟩, -⟩, -⟩
  have := hK 0 0
  simp [taskLength] at this

/-- The problem for one processor accepts the encoding of `one 1 1`. -/
example : noWaitFlowShopFixedProcessorsDec 1 (bitEncode (one 1 1)) = true := by
  have hw : WellFormed 1 (one 1 1) := by
    unfold WellFormed NoWaitFlowShopScheduling.WellFormed; decide
  simp [noWaitFlowShopFixedProcessorsDec, bitDecode_bitEncode, hw, one_feasible 1 1 le_rfl]

/-- It rejects the encoding of the well-formed instance `one 2 1`. -/
example : WellFormed 1 (one 2 1) ∧ noWaitFlowShopFixedProcessorsDec 1 (bitEncode (one 2 1)) =
    false := by
  refine ⟨by unfold WellFormed NoWaitFlowShopScheduling.WellFormed; decide, ?_⟩
  simp [noWaitFlowShopFixedProcessorsDec, bitDecode_bitEncode, long_infeasible]

/-- The number of processors is fixed: the problem for two processors rejects the feasible
one-processor instance `one 1 1`. -/
example : noWaitFlowShopFixedProcessorsDec 2 (bitEncode (one 1 1)) = false := by
  have hw : ¬ WellFormed 2 (one 1 1) := fun h => absurd h.2 (by decide)
  simp [noWaitFlowShopFixedProcessorsDec, bitDecode_bitEncode, hw]

/-- Malformed: the bound `0` with no jobs. The feasibility predicate holds vacuously. -/
example : NoWaitFlowShopSchedulingFeasible (1, [], 0) ∧
    ¬ WellFormed 1 ((1, [], 0) : NoWaitFlowShopSchedulingInstance) := by
  refine ⟨⟨fun _ j => j.elim0, ⟨⟨fun _ a => a.elim0, fun _ j => j.elim0, fun j => j.elim0,
    fun _ j => j.elim0⟩, fun j => j.elim0⟩, fun j => j.elim0⟩, fun h => absurd h.1.2.2 (by decide)⟩

/-- Malformed: a job with two tasks on one processor. -/
example : ¬ WellFormed 1 ((1, [[1, 1]], 2) : NoWaitFlowShopSchedulingInstance) :=
  fun h => absurd h.1.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : noWaitFlowShopFixedProcessorsDec 1 [true] = false := by
  have h : bitDecode (α := NoWaitFlowShopSchedulingInstance) [true] = none := rfl
  simp [noWaitFlowShopFixedProcessorsDec, h]

end MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopFixedProcessors
