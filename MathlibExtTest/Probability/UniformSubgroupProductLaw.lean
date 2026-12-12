/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UniformSubgroupProductLaw
import Mathlib.Tactic

/-! # Uniform subgroup products as finite sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan defines statistical distance and its event test. The ordered subgroup convolution law and exact support deficit are derived here. -/

open MathlibExt.Probability.UniformSubgroupProductLaw Finset
namespace UniformSubgroupProductLawTest
-- In the permutation group on three letters take the two different transposition
-- subgroups. The product of their generators occurs in one order and not the other.
private def a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
example : a*b ≠ b*a ∧ a*b ≠ a ∧ a*b ≠ b ∧ a*b ≠ 1 := by decide +kernel
example : ways (⊥ : Subgroup (Equiv.Perm (Fin 3))) ⊥ (1 : Equiv.Perm (Fin 3)) = 1 := by
  rw [fiber]; simp
end UniformSubgroupProductLawTest
