/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.LocallyNilpotentPolynomials

open MetaMathlibExt Polynomial

-- The translation has orbit 2n; each prime p divides the positive-index iterate at p.
example :
    let u : ℤ[X] := X + C 2
    0 < u.natDegree ∧
      (∀ n : ℕ, u.eval^[n] 0 = 2 * (n : ℤ)) ∧
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.eval^[p] 0) ∧
      (∃ b : ℤ, b ≠ 0 ∧ u = X + C b) := by
  intro u
  have orbit (n : ℕ) : u.eval^[n] 0 = 2 * (n : ℤ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [u, Nat.cast_succ]
      omega
  refine ⟨by rw [natDegree_X_add_C]; decide, orbit, ?_, ⟨2, by decide, rfl⟩⟩
  intro p _
  rw [orbit, mul_comm]
  exact dvd_mul_right _ _

-- Every prime divides the iterate at p - 1: for 2 this is the first iterate, and for
-- odd primes use Fermat's little theorem on the independently computed orbit.
example :
    let u : ℤ[X] := C 2 * X + C 2
    0 < u.natDegree ∧ (∀ n : ℕ, u.eval^[n] 0 = 2 * ((2 : ℤ) ^ n - 1)) ∧
      (∀ p : ℕ, p.Prime → 0 < p - 1 ∧ (p : ℤ) ∣ u.eval^[p - 1] 0) ∧
      (∃ a b : ℤ, b ≠ 0 ∧ (∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ a) ∧
        (∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → (p : ℤ) ∣ b) ∧ u = C a * X + C b) := by
  intro u
  have orbit (n : ℕ) : u.eval^[n] 0 = 2 * ((2 : ℤ) ^ n - 1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ]
      simp only [u, eval_add, eval_mul, eval_C, eval_X]
      ring
  refine ⟨by rw [natDegree_linear (by decide)]; decide, orbit, ?_,
    ⟨2, 2, by decide, ⟨2, Nat.prime_two, by decide⟩, fun _ _ hd ↦ hd, rfl⟩⟩
  intro p hp
  refine ⟨Nat.sub_pos_of_lt hp.one_lt, ?_⟩
  rw [orbit]
  by_cases h₂ : p = 2
  · subst p
    decide
  · have := Fact.mk hp
    have hne : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
      have := hp.two_le
      omega
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [ZMod.pow_card_sub_one_eq_one hne, sub_self, mul_zero]

-- Independently compute the degree, first return, and factor in the fixed-point family.
example :
    let u : ℤ[X] := X * X
    0 < u.natDegree ∧ u.eval^[1] 0 = 0 ∧ (∃ p : ℤ[X], p ≠ 0 ∧ u = X * p) := by
  intro u
  refine ⟨?_, by simp [u], ⟨X, X_ne_zero, rfl⟩⟩
  change 0 < (X * X : ℤ[X]).natDegree
  rw [← pow_two, natDegree_X_pow]
  decide

-- The orbit is 0, 2, 0; the cofactor -1 takes the required value at zero.
example :
    let u : ℤ[X] := (X - C 2) * (-1)
    0 < u.natDegree ∧ u.eval^[1] 0 = 2 ∧ u.eval^[2] 0 = 0 ∧
      (∃ (a : ℤ) (p : ℤ[X]), a ≠ 0 ∧ p.eval 0 = -1 ∧ u = (X - C a) * p) := by
  intro u
  refine ⟨?_, by norm_num [u], by norm_num [u, Function.iterate_succ_apply'],
    ⟨2, -1, by decide, by simp, rfl⟩⟩
  change 0 < (((X - C 2) * (-1)) : ℤ[X]).natDegree
  rw [mul_neg_one, natDegree_neg, natDegree_X_sub_C]
  decide

-- Client use of the new public classification for a two-cycle.
example : IsWeaklyLocallyNilpotentAt ((X - C 2) * (-1) : ℤ[X]) 0 ∅ := by
  have h : ((X - C 2) * (-1) : ℤ[X]) ∈
      {u : ℤ[X] | 0 < u.natDegree ∧ IsWeaklyLocallyNilpotentAt u 0 ∅} := by
    rw [locallyNilpotentAt_zero_classification]
    exact Or.inr ⟨2, -1, by decide, by simp, rfl⟩
  exact h.2
