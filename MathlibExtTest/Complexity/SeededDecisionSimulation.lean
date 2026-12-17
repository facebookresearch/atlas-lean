/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SeededDecisionSimulation
import Mathlib.Tactic

namespace SeededDecisionSimulationTest
open Complexity.SeededDecisionSimulation Finset

-- With two inputs of equal frequency, the pooled acceptance agrees exactly when the
-- generator always returns 0. But on the distinguished input the majority answer is false
-- although the test accepts on 3/4 of the uniform coins. The other input cancels its bias.
private def decideAt (x : Bool) (r : Fin 4) : Bool := if x then decide (r ≠ 0) else decide (r = 0)
example : (accept (decideAt true) + accept (decideAt false)) / 2 =
      (accept (fun _ : Unit ↦ decideAt true 0) + accept (fun _ : Unit ↦ decideAt false 0)) / 2 ∧
    accept (decideAt true) = 3/4 ∧
    (simulate (fun _ : Unit ↦ (0,0)) (fun r ↦ (decideAt true r,0)) [()]).1 = false := by
  have hz : (univ.filter (fun x : Fin 4 ↦ x ≠ 0)).card = 3 := by decide
  have ho : (univ.filter (fun x : Fin 4 ↦ x = 0)).card = 1 := by decide
  norm_num [accept,decideAt,simulate,tally,Finset.univ_unique,hz,ho]

-- At equality in the required margin the tie-breaking convention can return the wrong
-- answer: true wins on three of the uniform coins but only one of two generated coins.
example : tally (fun b : Bool ↦ (if b then 1 else 0, 2))
      (fun r : Fin 4 ↦ (decideAt true r, if r = 0 then 1 else 3)) [false,true] = (1,8) ∧
    (simulate (fun b : Bool ↦ (if b then 1 else 0, 2))
      (fun r : Fin 4 ↦ (decideAt true r, if r = 0 then 1 else 3)) [false,true]).1 = false := by
  decide

-- The generated roster works without identifying repeated generator outputs.
example (d u v : ℕ) (G : (Fin d → Bool) → Nat × Nat) (T : Nat → Bool × Nat)
    (hu : ∀ s, (G s).2 ≤ u) (hv : ∀ s, (T (G s).1).2 ≤ v) :
    (simulate G T (seeds d)).2 ≤ 2^d*(u+v) :=
  dyadic_cost d G T _ (seeds_spec d).1 (seeds_spec d).2.1 u v hu hv

end SeededDecisionSimulationTest
