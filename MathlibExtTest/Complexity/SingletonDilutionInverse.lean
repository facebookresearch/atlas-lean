/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SingletonDilutionInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Polynomial

example :
    let P : ℝ[X] := C (1/2)+C (1/2)*X
    let A := fun (g : ℝ) (F : ℝ[X]) x => g*(1-x)*F.derivative.eval x
    let B := fun (g : ℝ) (F : ℝ[X]) x => 2*A g F x*F.eval x
    (∀ x,A 1 P x=A (1/2) X x) ∧ ¬(∀ x∈({1/4,1/2,3/4}:Finset ℝ),B 1 P x=B (1/2) X x) := by
  intro P A B
  have first x : A 1 P x=A (1/2) X x := by simp [A,P]; ring
  refine ⟨first,fun both => ?_⟩
  have d : P.natDegree=1 := by
    dsimp only [P]; rw [add_comm,natDegree_add_C]; simp
  have th := (singleton_dilution_inverse 1 P X 0 1 0 (1/2) zero_lt_one (by omega)
    (by omega) (by simp) {1/4,1/2,3/4} (by norm_num)).mp
  have ans := th ⟨fun x _ => by simpa [A,mul_assoc] using first x,
    fun x hx => by simpa [B,A,mul_assoc] using both x hx⟩
  norm_num at ans
