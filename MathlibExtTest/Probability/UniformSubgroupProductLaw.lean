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
-- The two transposition subgroups: the product `a * b` has one representation in the order
-- (H, K) and none in the order (K, H), so the two ordered supports differ.
private def H : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {x | x = 1 ∨ x = a}
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp [a, Equiv.swap_mul_self]
  one_mem' := Or.inl rfl
  inv_mem' := by rintro x (rfl | rfl) <;> simp [a, Equiv.swap_inv]
private def K : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {x | x = 1 ∨ x = b}
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp [b, Equiv.swap_mul_self]
  one_mem' := Or.inl rfl
  inv_mem' := by rintro x (rfl | rfl) <;> simp [b, Equiv.swap_inv]

private theorem inter : H ⊓ K = ⊥ := by
  ext x
  simp only [Subgroup.mem_inf, Subgroup.mem_bot]
  constructor
  · rintro ⟨(h | h), (k | k)⟩ <;> first | exact h | exact k | (subst h; revert k; decide)
  · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩

private theorem hk : ways H K (a * b) = 1 := by
  rw [fiber, ite_eq_left ⟨⟨a, Or.inr rfl⟩, ⟨b, Or.inr rfl⟩, rfl⟩, inter, Subgroup.card_bot]

private theorem kh : ways K H (a * b) = 0 := by
  rw [fiber, ite_eq_right]
  rintro ⟨⟨y, hy⟩, ⟨x, hx⟩, e⟩
  rcases hy with rfl | rfl <;> rcases hx with rfl | rfl <;> revert e <;> decide

example : ways H K (a * b) = 1 ∧ ways K H (a * b) = 0 := ⟨hk, kh⟩

-- By the last part of `law`, the two ordered supports differ.
open Classical in
example :
    (univ.filter fun g : Equiv.Perm (Fin 3) ↦ ∃ x : H, ∃ y : K, (x : Equiv.Perm (Fin 3)) * y = g) ≠
      univ.filter fun g ↦ ∃ y : K, ∃ x : H, (y : Equiv.Perm (Fin 3)) * x = g := by
  intro e
  have L := law H K
  dsimp only at L
  have h := L.2.2.2.mpr (by convert e) (a * b)
  rw [hk, kh] at h
  exact absurd h (by decide)

end UniformSubgroupProductLawTest
