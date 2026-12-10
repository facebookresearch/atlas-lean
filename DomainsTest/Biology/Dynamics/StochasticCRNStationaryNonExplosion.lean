/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.StochasticCRNStationaryNonExplosion

/-! Tests for non-explosion from a finite invariant measure.

* The reversible autocatalytic pair `2X ⇌ 3X` with rate constants `1, 1`: complex balanced at
  `c = 1` (both reactions run at rate `1`), so the stochastic mass-action chain is non-explosive
  from every state, with the superlinear propensities `x (x - 1)` and `x (x - 1) (x - 2)`.
* The core lemma on a one-state space: the counting measure `1` is invariant for `PMF.pure`, so
  the clock sums with any positive rate diverge. -/

open MeasureTheory Filter

namespace MathlibExtTest.Biology.Dynamics.StochasticCRNStationaryNonExplosion

open MathlibExt.Biology.Dynamics
open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.StochasticCRNStationaryNonExplosion

/-- `2X → 3X` (reaction `0`) and `3X → 2X` (reaction `1`) on the single species `X`. -/
def autoPair : ReactionNetwork (Fin 1) (Fin 2) where
  src := ![fun _ => 2, fun _ => 3]
  prod := ![fun _ => 3, fun _ => 2]

theorem rate_autoPair (r : Fin 2) : autoPair.rate (fun _ => 1) (fun _ => 1) r = 1 := by
  simp [ReactionNetwork.rate]

/-- **Non-vacuity witness.** `2X ⇌ 3X` is complex balanced at `c = 1`. -/
theorem isComplexBalanced_autoPair : autoPair.IsComplexBalanced (fun _ => 1) (fun _ => 1) := by
  intro z
  simp only [Finset.sum_filter, Fin.sum_univ_two, rate_autoPair]
  simp only [autoPair, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact add_comm _ _

/-- The superlinear pair `2X ⇌ 3X` is non-explosive from every state. -/
example (x₀ : Fin 1 → ℕ) :
    ∀ᵐ ω ∂(StochasticCRNRegeneration.massAction autoPair (fun _ => 1)
        fun _ => (one_pos (α := ℝ)).le).inputMeasure,
      Tendsto ((StochasticCRNRegeneration.massAction autoPair (fun _ => 1)
        fun _ => (one_pos (α := ℝ)).le).jumpTime x₀ ω) atTop atTop :=
  ae_tendsto_jumpTime_of_isComplexBalanced autoPair (fun _ => one_pos) (fun _ => one_pos)
    isComplexBalanced_autoPair x₀

/-- The core lemma on a one-state space with the invariant measure `1`. -/
example (q : ℝ) (hq : 0 < q) :
    ∀ᵐ ω ∂StochasticCRNNonExplosion.JumpHold.inputMeasure (fun _ : Unit => PMF.pure ()),
      Tendsto (StochasticCRNNonExplosion.JumpHold.jumpTime (fun _ => q) () ω) atTop atTop :=
  JumpHold.ae_tendsto_jumpTime_of_invariant (μ := fun _ => 1) (fun _ => hq)
    (fun y => by simp) (by simp) one_ne_zero

end MathlibExtTest.Biology.Dynamics.StochasticCRNStationaryNonExplosion
