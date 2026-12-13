/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TernaryCollisionBlindOdds
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let p := (![20,16,12] : Fin 3 → ℚ); let q := (![14,14,20] : Fin 3 → ℚ)
    let r := (![12,18,18] : Fin 3 → ℚ)
    let draw := fun (a : Fin 3 → ℚ) (t : ℚ) i => (p i+t*a i)/(48*(1+t))
    let P := fun a t k => ∑ i : Fin 3,(draw a t i)^k
    P q 1 3=P r 1 3 ∧ P q 2 3=P r 2 3 ∧ P q 3 3≠P r 3 3 ∧ P q 3 2=P r 3 2 := by
  intro p q r draw P; norm_num [P,draw,p,q,r,Fin.sum_univ_three]
