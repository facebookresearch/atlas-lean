/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.JacobiZeroSumConstantsJacobiEqLegendreDavenportConstant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Simproc.Factors

/-!
# Tests for the Davenport constant of the Jacobi–Legendre weights

The prime modulus seven has constant two. The squarefree modulus `7 * 11 * 13` has
constant four, for distinguished primes seven and eleven. An arbitrary four-term
sequence has a weighted zero-sum subsequence, while the residues `143`, `91`, and `77`
have isolated nonzero prime coordinates and form a zero-sum-free triple.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7, Theorem 33
(`jis-2024-24.1.7-thm-33`).
-/

namespace MathlibExtTest.NumberTheory.JacobiZeroSumConstantsJacobiEqLegendreDavenportConstant

open MetaMathlibExt
open scoped ArithmeticFunction.Omega

set_option quotPrecheck false in
local notation "davenportSet" n:max A:max => {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod n,
  ∃ I : Finset (Fin k), I.Nonempty ∧
    ∃ a : Fin k → ZMod n, (∀ i ∈ I, a i ∈ A) ∧ ∑ i ∈ I, a i * x i = 0}

private theorem prime_constant : IsLeast (davenportSet 7 (jacobiEqSet 7 7)) 2 := by
  simpa only [show Ω 7 = 1 from by simp [ArithmeticFunction.cardFactors_apply]] using
    jacobi_eq_legendre_davenport_constant 7 7
      (by rw [Nat.squarefree_iff_nodup_primeFactorsList (by decide)]; simp)
      (by simp [Nat.primeFactors]) (by simp [ArithmeticFunction.cardFactors_apply])
      (by simp [Nat.primeFactors])

example (x : Fin 2 → ZMod 7) : ∃ I : Finset (Fin 2), I.Nonempty ∧
    ∃ a : Fin 2 → ZMod 7, (∀ i ∈ I, a i ∈ jacobiEqSet 7 7) ∧ ∑ i ∈ I, a i * x i = 0 :=
  prime_constant.1.2 x

example : 1 ∉ davenportSet 7 (jacobiEqSet 7 7) := by
  intro h
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (prime_constant.2 h)

private theorem composite_constant (p' : ℕ) (hp' : p' ∈ (1001 : ℕ).primeFactors) :
    IsLeast (davenportSet 1001 (jacobiEqSet 1001 p')) 4 := by
  simpa only [show Ω 1001 = 3 from by simp [ArithmeticFunction.cardFactors_apply]] using
    jacobi_eq_legendre_davenport_constant 1001 p'
      (by rw [Nat.squarefree_iff_nodup_primeFactorsList (by decide)]; simp)
      (by simp [Nat.primeFactors]) (by simp [ArithmeticFunction.cardFactors_apply]) hp'

example (x : Fin 4 → ZMod 1001) : ∃ I : Finset (Fin 4), I.Nonempty ∧
    ∃ a : Fin 4 → ZMod 1001, (∀ i ∈ I, a i ∈ jacobiEqSet 1001 7) ∧
      ∑ i ∈ I, a i * x i = 0 :=
  (composite_constant 7 (by simp [Nat.primeFactors])).1.2 x

example : IsLeast (davenportSet 1001 (jacobiEqSet 1001 11)) 4 :=
  composite_constant 11 (by simp [Nat.primeFactors])

example : ¬ ∃ I : Finset (Fin 3), I.Nonempty ∧ ∃ a : Fin 3 → ZMod 1001,
    (∀ i ∈ I, a i ∈ jacobiEqSet 1001 7) ∧ ∑ i ∈ I, a i * ![143, 91, 77] i = 0 := by
  classical
  rintro ⟨I, hI, a, ha, hs⟩
  have reject (p : ℕ) (hp : p.Prime) (hpn : p ∣ 1001) (i : Fin 3) (hi : i ∈ I)
      (hxi : ZMod.castHom hpn (ZMod p) (![143, 91, 77] i : ZMod 1001) ≠ 0)
      (hx : ∀ j : Fin 3, j ≠ i →
        ZMod.castHom hpn (ZMod p) (![143, 91, 77] j : ZMod 1001) = 0) : False := by
    let : Fact p.Prime := ⟨hp⟩
    let f := ZMod.castHom hpn (ZMod p)
    have hsum : ∑ j ∈ I, f (a j) * f (![143, 91, 77] j : ZMod 1001) = 0 := by
      simpa only [map_sum, map_mul, map_zero] using congrArg f hs
    rw [Finset.sum_eq_single_of_mem i hi] at hsum
    · exact mul_ne_zero ((ha i hi).1.map f).ne_zero hxi hsum
    · intro j _ hji
      simp only [hx j hji, mul_zero, f]
  obtain ⟨i, hi⟩ := hI
  fin_cases i
  · apply reject 7 (by decide) (by decide) 0 hi (by decide)
    intro j hj
    fin_cases j <;> first | exact (hj rfl).elim | decide
  · apply reject 11 (by decide) (by decide) 1 hi (by decide)
    intro j hj
    fin_cases j <;> first | exact (hj rfl).elim | decide
  · apply reject 13 (by decide) (by decide) 2 hi (by decide)
    intro j hj
    fin_cases j <;> first | exact (hj rfl).elim | decide

end MathlibExtTest.NumberTheory.JacobiZeroSumConstantsJacobiEqLegendreDavenportConstant
