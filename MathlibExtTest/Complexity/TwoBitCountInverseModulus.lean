/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoBitCountInverseModulus
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Marginalize the four underlying outcomes. This perturbation changes both sorted
-- biases but preserves the zero-count probability exactly.
example :
    let E := fun (p : ℚ) (f : ℕ → ℚ) => (1-p)*f 0+p*f 1
    let H := fun p q n => E p fun i => E q fun j => if i+j=n then 1 else 0
    (∀ i : Fin 3,H 0 (5/9) i.val=(![4/9,5/9,0] : Fin 3 → ℚ) i ∧
      H (1/3) (1/3) i.val=(![4/9,4/9,1/9] : Fin 3 → ℚ) i) ∧
      (∑ i : Fin 3,|H 0 (5/9) i.val-H (1/3) (1/3) i.val|)/2=(1/3)^2 := by
  intro E H; refine ⟨fun i => ?_,?_⟩
  · fin_cases i <;> norm_num [E,H]
  · norm_num [E,H,Fin.sum_univ_three]
