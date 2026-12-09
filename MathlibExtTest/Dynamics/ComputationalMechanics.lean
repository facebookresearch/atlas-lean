/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.ComputationalMechanics
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn

import Mathlib.Tactic

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Dynamics.ComputationalMechanics
open scoped ENNReal

namespace MathlibExtTest.Dynamics.ComputationalMechanics

/-- The law of the future of an i.i.d. fair-coin process. -/
noncomputable def fairCoinFuture : Measure (Future Bool) :=
  Measure.infinitePi fun _ => uniformOn (Set.univ : Set Bool)

/-- The predictive kernel of an i.i.d. fair coin: every past predicts the same future law. -/
noncomputable def fairCoinKernel : Kernel (Past Bool) (Future Bool) :=
  Kernel.const _ fairCoinFuture

-- Each symbol comes next with probability 1/2, whatever the past.
theorem fairCoin_next (p : Past Bool) (a : Bool) :
    fairCoinKernel p {f | f ⟨0, le_refl 0⟩ = a} = 2⁻¹ := by
  have h : {f : Future Bool | f ⟨0, le_refl 0⟩ = a}
      = @Function.eval {i : ℤ // 0 ≤ i} (fun _ => Bool) ⟨0, le_refl 0⟩ ⁻¹' ({a} : Set Bool) :=
    rfl
  rw [fairCoinKernel, Kernel.const_apply, fairCoinFuture, h,
    (measurePreserving_eval_infinitePi (fun _ : {i : ℤ // 0 ≤ i} => uniformOn (Set.univ : Set Bool))
      ⟨0, le_refl 0⟩).measure_preimage (measurableSet_singleton a).nullMeasurableSet,
    uniformOn_univ, Measure.count_singleton]
  simp

-- An i.i.d. fair coin has a single causal state.
example (p p' : Past Bool) :
    (Quotient.mk _ p : CausalStates Bool fairCoinKernel) = Quotient.mk _ p' :=
  Quotient.sound rfl

-- From that state, both symbols are emitted with probability 1/2.
example (p : Past Bool) (a : Bool) :
    (epsilonMachine fairCoinKernel).prob (Quotient.mk _ p) a = 2⁻¹ := by
  rw [epsilonMachine_prob, fairCoin_next]

-- Each symbol returns the machine to the single causal state.
example (p : Past Bool) (a : Bool) :
    (epsilonMachine fairCoinKernel).step (Quotient.mk _ p) a = some (Quotient.mk _ p) := by
  have hne : (epsilonMachine fairCoinKernel).prob (Quotient.mk _ p) a ≠ 0 := by
    rw [epsilonMachine_prob, fairCoin_next]
    norm_num
  rw [epsilonMachine_step_out _ _ a hne]
  exact congrArg some (Quotient.sound rfl)

-- A symbol of probability zero has no transition: a kernel that always predicts `true` first.
example (p : Past Bool) :
    (epsilonMachine (Kernel.const (Past Bool) (Measure.dirac (fun _ => true : Future Bool)))).step
      (Quotient.mk _ p) false = none := by
  apply epsilonMachine_step_of_prob_eq_zero
  rw [epsilonMachine_prob, Kernel.const_apply,
    Measure.dirac_apply' _ (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)]
  simp

end MathlibExtTest.Dynamics.ComputationalMechanics
