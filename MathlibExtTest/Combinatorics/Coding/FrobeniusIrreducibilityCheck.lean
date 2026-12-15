/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.FrobeniusIrreducibilityCheck
import Mathlib.Algebra.Polynomial.SpecificDegree

open Polynomial Polynomial.FrobeniusCheck

private abbrev P := (ZMod 2)[X]

-- The printed loop skips the degree-one check. The product of the two binary linear
-- factors then passes the terminal condition and every remaining check, but is reducible.
example : let f : P := X * (X + C 1)
    f.Monic ∧ f.natDegree = 2 ∧ f ∣ X ^ (2 ^ 2) - X ∧
    (∀ d : ℕ, d ∣ 2 → d ≠ 1 → d ≠ 2 → IsCoprime f (X ^ (2 ^ d) - X)) ∧
    ¬ Irreducible f ∧ accepts f = false := by
  intro f
  have hm : f.Monic := monic_X.mul (monic_X_add_C 1)
  have hd : f.natDegree = 2 := by
    change (X * (X + C 1) : P).natDegree = 2
    rw [natDegree_mul X_ne_zero (monic_X_add_C 1).ne_zero, natDegree_X, natDegree_X_add_C]
  have hdvd : f ∣ X ^ (2 ^ 2) - X := by
    have h : f = (X : P) ^ (2 ^ 1) - X := by rw [CharTwo.sub_eq_add]; simp [f]; ring
    rw [h]
    exact dvd_pow_pow_sub_self_of_dvd (one_dvd 2)
  have hred : ¬Irreducible f := by
    intro h
    rcases h.isUnit_or_isUnit (show f = X * (X + C 1) from rfl) with hu | hu
    · exact irreducible_X.not_isUnit hu
    · have hz := natDegree_eq_zero_of_isUnit hu
      rw [natDegree_X_add_C] at hz
      omega
  refine ⟨hm, hd, hdvd, fun d hd h₁ h₂ ↦ ((Nat.dvd_prime Nat.prime_two).mp hd).elim
    (fun e ↦ (h₁ e).elim) (fun e ↦ (h₂ e).elim), hred, ?_⟩
  simpa only [Bool.not_eq_true] using mt (accepts_iff f hm (by omega)).mp hred

-- The binary quadratic with neither zero nor one as a root passes the modular check.
example : let f : P := X ^ 2 + X + 1
    accepts f = true := by
  intro f
  have h₁ : ((X : P)^2).degree > (X : P).degree := by simp
  have hm₁ := (monic_X_pow (R := ZMod 2) 2).add_of_left h₁
  have h₂ : ((X : P)^2 + X).degree > (1 : P).degree := by
    rw [degree_add_eq_left_of_degree_lt h₁]; simp
  have hm : f.Monic := hm₁.add_of_left h₂
  have hd : f.natDegree = 2 := by
    change natDegree (X^2 + X + (1 : P)) = 2
    rw [natDegree_add_eq_left_of_degree_lt h₂, natDegree_add_eq_left_of_degree_lt h₁]
    simp
  apply (accepts_iff f hm (by omega)).mpr
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [Finset.mem_Icc, hd]; decide)
  intro x
  have hx : x = 0 ∨ x = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x
  rcases hx with rfl | rfl
  · simp [f, IsRoot.def]
  · simp [f, IsRoot.def]; decide
