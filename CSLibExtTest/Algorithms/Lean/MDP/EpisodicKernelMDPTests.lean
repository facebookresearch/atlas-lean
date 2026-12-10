/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.EpisodicKernelMDP
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Tests for values of Markov policies in episodic MDPs with measurable kernels

One state, one action and two stages, with the reward `1` at each stage: the values at the stages
`0`, `1` and `2` are `2`, `1` and `0`, by the Bellman equation and the value `0` at the last stage,
and the action value at stage `0` is `2`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace Cslib.Algorithms.Lean.MarkovDecision.EpisodicKernelMDPTests

-- The transitions stay in the only state; the reward is `1` at both stages.
noncomputable def P : Fin 2 → Kernel (Unit × Unit) Unit :=
  fun _ => Kernel.deterministic (fun _ => ()) measurable_const

def r : Fin 2 → Unit × Unit → ℝ := fun _ _ => 1

def π : Fin 2 → Unit → Unit := fun _ _ => ()

theorem hπ : ∀ h, Measurable (π h) := fun _ => measurable_const

theorem hr : ∀ h, Measurable (r h) := fun _ => measurable_const

theorem hr01 : ∀ h xa, r h xa ∈ Icc (0 : ℝ) 1 := fun _ _ => ⟨zero_le_one, le_rfl⟩

instance instIsMarkovKernelP (h : Fin 2) : IsMarkovKernel (P h) := by
  unfold P
  infer_instance

theorem value_two : EpisodicKernelMDP.policyValue P r π hπ 2 () = 0 :=
  EpisodicKernelMDP.policyValue_last hπ ()

theorem value_one : EpisodicKernelMDP.policyValue P r π hπ 1 () = 1 := by
  have := EpisodicKernelMDP.policyValue_castSucc (P := P) hr hr01 hπ 1 ()
  rw [show Fin.castSucc (1 : Fin 2) = 1 from rfl] at this
  rw [this, EpisodicKernelMDP.actionValue, show Fin.succ (1 : Fin 2) = 2 from rfl]
  have h2 : ∀ x : Unit, EpisodicKernelMDP.policyValue P r π hπ 2 x = 0 := fun _ => value_two
  simp [h2, r]

theorem value_zero : EpisodicKernelMDP.policyValue P r π hπ 0 () = 2 := by
  have := EpisodicKernelMDP.policyValue_castSucc (P := P) hr hr01 hπ 0 ()
  rw [show Fin.castSucc (0 : Fin 2) = 0 from rfl] at this
  rw [this, EpisodicKernelMDP.actionValue, show Fin.succ (0 : Fin 2) = 1 from rfl]
  have h1 : ∀ x : Unit, EpisodicKernelMDP.policyValue P r π hπ 1 x = 1 := fun _ => value_one
  simp [h1, r]
  norm_num

theorem actionValue_zero : EpisodicKernelMDP.actionValue P r π hπ 0 ((), ()) = 2 := by
  rw [show ((), ()) = ((), π 0 ()) from rfl, ← EpisodicKernelMDP.policyValue_castSucc hr hr01 hπ]
  exact value_zero

end Cslib.Algorithms.Lean.MarkovDecision.EpisodicKernelMDPTests
