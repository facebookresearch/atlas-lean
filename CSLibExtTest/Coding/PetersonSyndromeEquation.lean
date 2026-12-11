/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.PetersonSyndromeEquation
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

open Cslib.CodingTheory.Peterson Polynomial Finset

namespace CSLibExtTest.Coding.PetersonSyndromeEquation

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev K := ZMod 5

private def b : Fin 2 → K := ![1, 2]

private lemma loc : locator b = (1 - X) * (1 - C (2 : K) * X) := by
  simp [locator, Fin.prod_univ_two, b]

private lemma desc : descriptor b b = -X := by
  have h₀ : (univ.erase 0 : Finset (Fin 2)) = {1} := by decide
  have h₁ : (univ.erase 1 : Finset (Fin 2)) = {0} := by decide
  simp only [descriptor, Fin.sum_univ_two, h₀, h₁, prod_singleton]
  change C ((1 : K) * 1) * (1 - C (2 : K) * X) + C ((2 : K) * 2) * (1 - C (1 : K) * X) = _
  rw [show (2 : K) * 2 = -1 by decide]
  simp only [one_mul, C_1, C_neg, map_ofNat]
  ring

private lemma syn : syndrome b b 3 = -X - 3 * X ^ 2 := by
  let p (i : ℕ) := ∑ j, b j * b j ^ (i + 1)
  have h₀ : p 0 = 0 := by decide +revert +kernel
  have h₁ : p 1 = -1 := by dsimp [p, Fin.sum_univ_two, b]; decide
  have h₂ : p 2 = -3 := by dsimp [p, Fin.sum_univ_two, b]; decide
  change (∑ i ∈ range 3, C (p i) * X ^ i) = _
  rw [sum_range_succ, sum_range_succ, sum_range_succ, h₀, h₁, h₂]
  simp only [sum_range_zero, C_0, zero_mul, C_neg, C_1, map_ofNat, pow_one, zero_add]
  ring

/-- **A three-syndrome false candidate.** Over the field with five elements, take two errors
with locators $1,2$ and matching magnitudes $1,2$. The length-three syndrome admits the
candidate $1-3X$ with the true descriptor $-X$, although the true locator does not divide
that candidate. The maximum of the two cross-degree sums equals three.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.1(5), p. 262, asks for divisibility when the
cross-degree sums are strictly below the truncation length. The example at equality over the
five-element field is constructed here. -/
public theorem spurious_candidate :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let a : Fin 2 → ZMod 5 := ![1, 2]
    X ^ 3 ∣ (1 - 3 * X) * syndrome a a 3 - descriptor a a ∧
      (¬locator a ∣ 1 - 3 * X) ∧
      max ((1 - 3 * X : (ZMod 5)[X]).degree + (descriptor a a).degree)
        ((locator a).degree + (descriptor a a).degree) = 3 := by
  change (X ^ 3 ∣ (1 - 3 * X) * syndrome b b 3 - descriptor b b) ∧
    (¬locator b ∣ 1 - 3 * X) ∧
    max ((1 - 3 * X : K[X]).degree + (descriptor b b).degree)
      ((locator b).degree + (descriptor b b).degree) = 3
  rw [syn, desc, loc]
  refine ⟨⟨9, by ring⟩, ?_, ?_⟩
  · intro hd
    have he := eval_eq_zero_of_dvd_of_eval_eq_zero (x := (1 : K)) hd (by simp)
    simp only [eval_sub, eval_one, eval_mul, eval_ofNat, eval_X, mul_one] at he
    exact (by decide : (1 : K) - 3 ≠ 0) he
  · have hd (k : K) (hk : k ≠ 0) : (1 - C k * X).degree = 1 := by
      rw [degree_sub_eq_right_of_degree_lt, degree_C_mul_X hk]
      rw [degree_one, degree_C_mul_X hk]; decide
    have h1 : (1 - X : K[X]).degree = 1 := by simpa using hd 1 one_ne_zero
    have h3 : (1 - 3 * X : K[X]).degree = 1 := by simpa only [map_ofNat] using hd 3 (by decide)
    rw [degree_mul, degree_neg, degree_X, h1, hd 2 (by decide), h3]
    decide

-- At length six, all candidates meeting the cross-degree bound contain both true factors.
example {E₁ Γ₁ : K[X]} (h : X ^ 6 ∣ E₁ * syndrome b b 6 - Γ₁)
    (hd : max (E₁.degree + (descriptor b b).degree) ((locator b).degree + Γ₁.degree) < 6) :
    (1 - X) * (1 - C (2 : K) * X) ∣ E₁ := by
  rw [← loc]
  apply locator_dvd_candidate b b _ _ _ 6 E₁ Γ₁ h
  · exact hd
  · decide +kernel
  · intro i j
    exact (show ∀ i j, b i = b j → i = j by decide +kernel) i j
  · decide +kernel

end CSLibExtTest.Coding.PetersonSyndromeEquation
