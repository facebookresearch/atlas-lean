/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.STDPCounterMachines
import Mathlib.Tactic.NormNum

open STDPCounterMachine

-- Algorithm 1, line 30: a move from 1 to 0 in a two-state machine.
-- Evaluate the signed formula in the integers, not with truncated natural subtraction.
example : 3 * ((2 - 1 : ℤ) - (0 - 1)) + 1 = 7 ∧ (7 : ℤ) > 3 := by decide
example : triggerIndex 1 1 0 = 1 ∧ triggerIndex 1 0 1 = 1 := by decide
example : triggerIndex 4 1 4 = 4 ∧ triggerIndex 4 4 1 = 4 := by decide

-- A subthreshold analog read must not change the state synapse.
example : statePlasticity (1/10) (9/10) (1/10) (3/10) 1 0 0 (3/10) = 3/10 := by
  norm_num [statePlasticity, min_def, max_def]

-- The geometric rule has a hard floor at zero, but no largest encoded counter.
example : counterPlasticity 0 0 1 1 0 = 0 := by norm_num [counterPlasticity, max_def]
example : counterPlasticity (7/8) 1 0 0 1 = 15/16 := by norm_num [counterPlasticity]
example : counterPlasticity (7/8) 0 1 1 0 = 3/4 := by norm_num [counterPlasticity, max_def]
example : counterPlasticity (7/8) 1 1 1 1 = 7/8 := by norm_num [counterPlasticity]

-- A nonempty accepting word with no epsilon transition anywhere. The two machine states are
-- false (initial) and true (final); the only transition consumes 0 and leaves counters alone.
private def nextState (q : Bool) (label : Option Bool) : Option Bool :=
  if !q && label == some false then some true else none

example : nextState false (some false) = some true ∧ (∀ a, nextState true a = none) ∧
    (∀ q, nextState q none = none) := by
  refine ⟨rfl, fun _ => rfl, ?_⟩
  intro q
  cases q <;> rfl

-- A detector reports its label exactly when it is the unique active detector. The outer none
-- is no detection (∅); some none is detection of a genuine epsilon transition (ε).
private def detectedLabel : List (Option Bool) → Option (Option Bool)
  | [a] => some a
  | _ => none

-- Algorithm 1 builds just the detector for the regular 0 transition in this machine. Whether
-- it fires or not, the network cannot produce the terminal ε demanded by the printed criterion.
example (fires : Bool) :
    detectedLabel (if fires then [some false] else []) ≠ some none := by cases fires <;> decide