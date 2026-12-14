/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CyclicExponentSystems

open GroupKnapsack

private def targetWord : List (CyclicExponentFactor Unit) := [.const (-1), .power 1 ()]

-- Exponent sum 2 satisfies this equation when the common base has order two.
example {G : Type*} [Group G] (g : G) (order : orderOf g = 2) :
    ((targetWord.map (CyclicExponentFactor.instantiate g)).map
      (ExponentFactor.eval (fun _ => 3))).prod = 1 := by
  apply (cyclic_word_eq_one_iff g _ targetWord).mpr
  rw [order]
  exact ⟨1, rfl⟩

-- Exponent sum 1 does not satisfy it.
example {G : Type*} [Group G] (g : G) (order : orderOf g = 2) :
    ((targetWord.map (CyclicExponentFactor.instantiate g)).map
      (ExponentFactor.eval (fun _ => 2))).prod ≠ 1 := by
  intro h
  have hdvd := (cyclic_word_eq_one_iff g _ targetWord).mp h
  rw [order] at hdvd
  change (2 : Int) ∣ 1 at hdvd
  obtain ⟨k, hk⟩ := hdvd
  omega

private def signedWord : List (CyclicExponentFactor Unit) :=
  [.const (-3), .power 2 (), .power (-1) ()]
private def sharedWord : List (CyclicExponentFactor Unit) := [.power 2 (), .const (-6)]

-- A shared assignment makes both affine forms equal to zero, including a negative coefficient.
example {G : Type*} [Group G] (g : G) (infinite : orderOf g = 0) :
    ExponentSystemSolvable (cyclicExponentSystem g [signedWord, sharedWord]) := by
  apply (exponentSystemSolvable_cyclic_iff_of_orderOf_eq_zero g _ infinite).mpr
  refine ⟨fun _ => 3, ?_⟩
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> rfl
