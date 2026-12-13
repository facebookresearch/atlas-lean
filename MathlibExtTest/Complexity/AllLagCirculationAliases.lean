/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AllLagCirculationAliases
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- The sign-contrast blocks for two concrete orientations have equal squares
-- but unequal oriented cubes. This rules out coincidence caused merely by a
-- transient direction that dies after two steps.
open Matrix in
example :
    let J := fun a b : ℚ => (!![0,-a,-b,0;a,0,0,b;b,0,0,-a;0,-b,a,0] : Matrix (Fin 4) (Fin 4) ℚ)
    let A := J (3/5) (4/5); let B := J (4/5) (3/5)
    A^2=B^2 ∧ (A^3) 1 0≠(B^3) 1 0 ∧ (A^3) 1 0+(A^3) 0 1=(B^3) 1 0+(B^3) 0 1 := by
  intro J A B; constructor
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A,B,J,pow_two,Matrix.mul_apply,Fin.sum_univ_four]
  · norm_num [A,B,J,pow_succ,Matrix.mul_apply,Fin.sum_univ_four]
