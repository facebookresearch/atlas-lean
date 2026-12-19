/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FourOverordersOfTheCyclicQuarticPowerOrderAtThree

import Mathlib.Tactic

open MetaMathlibExt QuadraticAlgebra

example :
    let B := QuadraticAlgebra ℤ 10 0
    let O := QuadraticAlgebra B (10 + 3 * omega) 0
    let a : O := omega
    (Algebra.adjoin ℤ {a}).toSubmodule.toAddSubgroup.index = 9 ∧
      conductor ℤ a = Ideal.span {(3 : O)} := by
  obtain ⟨_, _, _, _, _, _, _, h, c⟩ := cyclic_quartic_maximal_order_at_three
  exact ⟨h, c⟩

example :
    let B := QuadraticAlgebra ℤ 10 0
    let O := QuadraticAlgebra B (10 + 3 * omega) 0
    ∃ U : Finset (Fin 2) → Subalgebra ℤ O, Function.Injective U ∧
      ∀ s, (U s).toSubmodule.toAddSubgroup.index = 3 ^ s.card := by
  obtain ⟨_, U, _, _, _, _, _, _, _, inj, _, h⟩ := four_overorders_cyclic_quartic_at_three
  exact ⟨U, inj, fun s ↦ (h s).1⟩
