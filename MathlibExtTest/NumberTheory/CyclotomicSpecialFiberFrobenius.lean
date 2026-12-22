/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CyclotomicSpecialFiberFrobenius

#print axioms NumberField.cyclotomic_special_fiber_frobenius_image_kernel_and_fibers

open scoped NumberField

example {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {9} ℚ K]
    {ζ : K} (z : IsPrimitiveRoot ζ 9) :
    let Q := 𝓞 K ⧸ Ideal.span {(3 : 𝓞 K)}
    let F (x : Q) := x ^ 3
    Nat.card (Set.range F) = 9 ∧ Nat.card {y : Set.range F // IsUnit y.val} = 6 ∧
      ∀ x, Nat.card {y // F y = F x} = 81 := by
  intro Q F
  obtain ⟨_, _, _, _, fibers, size, units⟩ :=
    NumberField.cyclotomic_special_fiber_frobenius_image_kernel_and_fibers (p := 3) 1 z 1
  exact ⟨size, units, fibers⟩
