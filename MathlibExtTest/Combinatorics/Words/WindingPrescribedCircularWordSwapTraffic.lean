/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.WindingPrescribedCircularWordSwapTraffic
public meta import MathlibExt.Combinatorics.Words.WindingPrescribedCircularWordSwapTraffic

import Mathlib.Tactic
open RingWordTraffic

example : ledger 3 (fun (_ _ : Fin 3) => 1) [(0,3),(1,-2),(2,2)] = 4 := by decide

private def exampleLap : List (Fin 3 × ℤ) := [(0,3),(1,-2),(2,2)]
example : ∃ p t, Walk 3 exampleLap p t ∧ (∀ x ∈ t, 0 ≤ x.2 ∧ x.2 < 3) ∧ p.length = 4 := by
  obtain ⟨p,t,_,path,_,_,homeLap,_,pay⟩ := (home 3 (by decide) exampleLap (by decide)).mp
    (by decide)
  refine ⟨p,t,path,homeLap,?_⟩
  have cost := pay (fun _ _ => 1) (fun _ _ => rfl)
  have total : ledger 3 (fun _ _ => 1) exampleLap = 4 := by decide
  simpa [total] using cost
