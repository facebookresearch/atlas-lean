/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ForwardOnlyExpectedCounts
import Mathlib.Algebra.Field.Rat

/-!
# Tests for terminating forward–backward counts

A four-state weighted model with a direct Start-to-End edge and unequal exit weights.
The observations are `true, false, true`; position zero does not emit.
-/

@[expose] public section

set_option autoImplicit false

namespace DomainsTest.Biology.ComputationalBiology.ForwardOnlyExpectedCounts

open MathlibExt.Probability.HiddenMarkovForwardCounts
open Domains.Biology.ComputationalBiology.ForwardOnlyExpectedCounts

private def model : StartEndHMM (Fin 4) Bool ℕ where
  start := 0
  stop := 3
  trans := ![![0, 1, 2, 5], ![0, 2, 1, 3], ![0, 3, 1, 4], ![0, 0, 0, 0]]
  emit := ![fun _ => 0, fun b => if b then 2 else 1, fun b => if b then 1 else 3, fun _ => 0]

private def obs (k : ℕ) : Bool := decide (k = 1 ∨ k = 3)

example : backwardWeight model obs 3 1 1 = 98 := by decide +kernel

-- No emission is read on the only edge of the empty sequence.
example : model.transFinish 0 3 (model.transSweep obs 0 3 0) = (5, 5) := by decide +kernel
example : model.emitFinish (model.emitSweep obs 3 false 0) = (5, 0) := by decide +kernel

-- Counts on the first edge, repeated internal edges, and the terminal edge are different.
example : model.transFinish 0 1 (model.transSweep obs 0 1 3) = (424, 196) := by decide +kernel
example : model.transFinish 1 1 (model.transSweep obs 1 1 3) = (424, 184) := by decide +kernel
example : model.transFinish 1 3 (model.transSweep obs 1 3 3) = (424, 336) := by decide +kernel

-- Counting both occurrences of `true` can exceed the total sequence weight.
example : model.emitFinish (model.emitSweep obs 1 true 3) = (424, 532) := by decide +kernel

example : (∑ k ∈ Finset.range 3, model.forwardProb obs k 1 * model.trans 1 1 *
    model.emit 1 (obs (k + 1)) * backwardWeight model obs 3 (k + 1) 1) = 184 := by
  simpa [model] using (transitionSweep_spec model obs 1 1 3).2.symm.trans
    (show (model.transFinish 1 1 (model.transSweep obs 1 1 3)).2 = 184 by decide +kernel)

example : (∑ k ∈ Finset.range 3, if obs (k + 1) = true then
    model.forwardProb obs (k + 1) 1 * backwardWeight model obs 3 (k + 1) 1 else 0) = 532 :=
  (emissionSweep_spec model obs 1 true 3).2.symm.trans (by decide +kernel)

-- Prefix sums end before the silent edge: the path 0,1,1 contributes four to the self-loop.
example : model.transPathSum obs 1 1 2 1 = 4 :=
  ((transitionSweep_spec model obs 1 1 2).1 2 1).symm.trans (by decide +kernel)

-- A support list with zeros omitted, including the empty incoming list for Start.
private def pred (m : Fin 4) : Finset (Fin 4) := Finset.univ.filter fun n => model.trans n m ≠ 0

example : (rollingCounts model pred (.transition 1 1) obs 2).2 1 = 4 := by decide +kernel
example : (rollingCounts model pred (.emission 1 true) obs 2).2 2 = 6 := by decide +kernel

example : model.transFinish 1 3 (rollingCounts model pred (.transition 1 3) obs 3) =
    (424, 336) := by decide +kernel

example : Fintype.card (SiteVisit pred) = 22 := by decide +kernel

-- A side-five pair grid, with five parameters in batches of two, takes three passes.
example : Fintype.card (Fin 3 × (Fin 2 → Fin 5) × SiteVisit pred) = 1650 := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    show Fintype.card (SiteVisit pred) = 22 by decide +kernel]
  decide

-- The bound from the schedule uses the maximum *outgoing* degree (three).
example : Fintype.card (Fin 3 × (Fin 2 → Fin 5) × SiteVisit pred) ≤ 2100 :=
  (rollingSchedule_bounds (D := 3) pred (by decide +kernel) 5 1 2 3 2 (by decide)).2.2.2

-- For two sequences of lengths one and three there are two self-loops, two exits,
-- three readings of true and one of false after normalization by each sequence's likelihood.
private def coin : StartEndHMM (Fin 3) Bool ℚ where
  start := 0
  stop := 2
  trans := ![![0, 1/2, 1/2], ![0, 1/2, 1/2], ![0, 0, 0]]
  emit := ![fun _ => 0, fun _ => 1/2, fun _ => 0]

private def lengthOf (b : Bool) : ℕ := if b then 3 else 1

example : coin.baumWelchTrans lengthOf (fun _ => obs) 1 1 = 1/2 := by
  rw [baumWelchTrans_eq_forwardBackward]
  decide +kernel

example : coin.baumWelchEmit lengthOf (fun _ => obs) 1 true = 3/4 := by
  rw [baumWelchEmit_eq_forwardBackward]
  decide +kernel

end DomainsTest.Biology.ComputationalBiology.ForwardOnlyExpectedCounts
