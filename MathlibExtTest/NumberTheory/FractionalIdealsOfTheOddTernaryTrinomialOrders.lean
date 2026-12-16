/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FractionalIdealsOfTheOddTernaryTrinomialOrders

import Mathlib.Tactic

open MetaMathlibExt Module

variable {O : Type*} [CommRing O] [IsDomain O] [CharZero O] [Algebra ℤ_[3] O]
  [IsDiscreteValuationRing O] (m : ℕ) (a u : O) (b : Basis (Fin (m + 1) ⊕ Fin m) ℤ_[3] O)
  (lo : ∀ i : Fin (m + 1), b (.inl i) = a ^ i.val)
  (hi : ∀ i : Fin m, b (.inr i) = a ^ i.val * u)
  (rel : a ^ (2 * m + 1) = 9 * (a + 1)) (U : 3 * u = a ^ (m + 1)) (hu : Irreducible u)

example : ∃ L : Fin (m + 1) → Subalgebra ℤ_[3] O,
    ∀ j, (L j).toSubmodule.toAddSubgroup.index = 3 ^ j.val := by
  obtain ⟨L, _, h, _⟩ := odd_trinomial_order_conductor_chain m a u b lo hi rel U hu
  exact ⟨L, fun j ↦ (h j).1⟩

example (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]
    (I : AddSubgroup K) (N : ∃ x ∈ I, x ≠ 0)
    (M : ∀ s ∈ Algebra.adjoin ℤ_[3] {a}, ∀ x ∈ I, algebraMap O K s * x ∈ I)
    (B : ∃ d : O, d ≠ 0 ∧ ∀ x ∈ I, ∃ z : O, algebraMap O K d * x = algebraMap O K z) :
    ∃ j : Fin (m + 1), ∃ c : K, c ≠ 0 ∧
      ∀ x ∈ I, ∃ s ∈ Algebra.adjoin ℤ_[3] {a}, ∃ z : O,
        c * algebraMap O K (s + a ^ j.val * z) = x := by
  obtain ⟨j, ⟨c, h, E⟩, _⟩ :=
    (fractional_ideal_classes_odd_ternary_trinomials K m a u b lo hi rel U hu).1 I N M B
  refine ⟨j, c, h, ?_⟩
  intro x hx
  change x ∈ (I : Set K) at hx
  rw [E] at hx
  obtain ⟨_, ⟨s, S, z, rfl⟩, X⟩ := hx
  exact ⟨s, S, z, X⟩
