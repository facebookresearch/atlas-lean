/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BiasedParityIndependenceCriterion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, 0 < |m i| ∧ |m i| < 1)
    (A : Finset (Fin n)) (hA : A.Nonempty) :
    let E := fun (f : BoolCube n → ℝ) => ∑ x : BoolCube n,
      (∏ i, (1+m i*cubeVal (x i))/2) * f x
    E (fun x => cubeChi n A x*cubeChi n A x) ≠ E (cubeChi n A)*E (cubeChi n A) := by
  intro E eq
  have dis := ((biased_parity_independence_criterion m hm).1 A A).mp eq
  exact hA.ne_empty (by simpa using dis)
