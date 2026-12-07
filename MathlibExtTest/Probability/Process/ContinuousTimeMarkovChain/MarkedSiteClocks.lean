/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.MarkedSiteClocks
import Mathlib.Tactic.NormNum

/-! # Regression examples for finite marked site clocks -/

open Finset

namespace ProbabilityTheory.FiniteParticleSystem

private def initial : Unit → Fin 3 := fun _ => 0
private def rate (_ : Unit) (_ : Unit → Fin 3) (_ : Fin 3) : ℝ := 1

private theorem endpoint_one : lowerEndpoint rate 2 () initial (1 : Fin 3) = 0 := by
  have h : (univ.erase (0 : Fin 3)).filter (· < (1 : Fin 3)) = ∅ := by decide
  simp only [lowerEndpoint, initial, h, sum_empty]

private theorem endpoint_two : lowerEndpoint rate 2 () initial (2 : Fin 3) = 1 / 2 := by
  have h : (univ.erase (0 : Fin 3)).filter (· < (2 : Fin 3)) = {1} := by decide
  simp only [lowerEndpoint, initial, h, sum_singleton, rate]

-- The first interval is [0, 1/2); the next begins at 1/2.
example : Accepts rate 2 () initial (1 : Fin 3) 0 := by
  norm_num [Accepts, endpoint_one, initial, rate]

example : ¬ Accepts rate 2 () initial (1 : Fin 3) (1 / 2) := by
  norm_num [Accepts, endpoint_one, initial, rate]

example : Accepts rate 2 () initial (2 : Fin 3) (1 / 2) := by
  norm_num [Accepts, endpoint_two, initial, rate]

-- There are no updates at all with an empty list of rings.
example (ω : ClockInput Unit) : runRings rate 2 ω initial [] = initial := rfl

-- The first ring uses exactly one holding-time increment.
example (ω : ClockInput Unit) : ringTime ω () 0 = (ω () 0).1 := by
  simp [ringTime]

end ProbabilityTheory.FiniteParticleSystem
