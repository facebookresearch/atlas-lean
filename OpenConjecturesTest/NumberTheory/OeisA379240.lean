/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA379240.Statement
public import Mathlib.Tactic.NormNum
public meta import OpenConjectures.NumberTheory.OeisA379240.Statement
public import Lean.Elab.Command

@[expose] public section

open OpenConjectures.NumberTheory.OeisA379240

example : leastPrimeAtLeast 2 = 2 := by
  apply Nat.le_antisymm
  · exact Nat.find_min' (Nat.exists_infinite_primes 2) ⟨by decide, by decide⟩
  · exact leastPrimeAtLeast_ge 2
example : leastPrimeAtLeast 4 = 5 := by
  have hlo := leastPrimeAtLeast_ge 4
  have hhi : leastPrimeAtLeast 4 ≤ 5 :=
    Nat.find_min' (Nat.exists_infinite_primes 4) ⟨by decide, by decide⟩
  have hp := leastPrimeAtLeast_prime 4
  have hne : leastPrimeAtLeast 4 ≠ 4 := by
    intro h
    exact (by decide : ¬ Nat.Prime 4) (h ▸ hp)
  omega
example : primorialBaseExp 0 = 1 := by simp [primorialBaseExp, primorialBaseExpFrom]

-- Finite evaluated values of the explicitly sourced constructions, not theorem credit.
run_cmd do
  unless arithmeticDerivative 0 == 0 && arithmeticDerivative 1 == 0 &&
      arithmeticDerivative 4 == 4 && arithmeticDerivative 6 == 5 do
    throwError "Arithmetic derivative source values failed"
run_cmd do
  unless primorialBaseLog 4 == 2 && primorialBaseLog 625 == 24 &&
      primorialBaseLog 2500 == 26 do
    throwError "Primorial logarithm source values failed"
run_cmd do
  unless primorialBaseExp 2 == 3 && primorialBaseExp 24 == 625 &&
      primorialBaseExp 26 == 1875 do
    throwError "Mixed-radix exponential source values failed"
run_cmd do
  unless primorialDefect 4 == 1 && primorialDefect 625 == 0 &&
      primorialDefect 2500 == 625 do
    throwError "Primorial defect source values failed"

example : HasSubprimeFactorExponents 1 := by
  unfold HasSubprimeFactorExponents
  simp
example : ¬ HasSubprimeFactorExponents 0 := by
  intro h
  have source_meaning : 0 < (0 : ℕ) ∧
      ∀ p ∈ (0 : ℕ).factorization.support, (0 : ℕ).factorization p < p := h
  exact (by decide : ¬ 0 < (0 : ℕ)) source_meaning.1

-- A repeated feature must retain its original label, not its last-occurrence rank.
example : firstOccurrenceRestrictedGrowth (fun n : ℕ => n % 2) 3 = 1 := by decide
example : firstOccurrenceRestrictedGrowth (fun n : ℕ => n % 2) 4 = 2 := by decide
example : firstOccurrenceRestrictedGrowth (fun _ : ℕ => (7 : ℕ)) 5 = 1 := by decide

run_cmd do
  unless decide (HasSubprimeFactorExponents 2) &&
      !decide (HasSubprimeFactorExponents 4) &&
      firstOccurrenceRestrictedGrowth isolatedOrDerivativeFeature 11 == 2 &&
      firstOccurrenceRestrictedGrowth isolatedOrDerivativeFeature 60 == 42 &&
      firstOccurrenceRestrictedGrowth derivativeGcdDefectFeature 60 == 42 do
    throwError "Feature or first-occurrence labels failed"

-- Fixed positive domain and mathematical equality remain unchanged across controls.
example (h : primorial_defect_restricted_growth_equality) :
    ∀ n : ℕ, 1 ≤ n →
      firstOccurrenceRestrictedGrowth isolatedOrDerivativeFeature n =
        firstOccurrenceRestrictedGrowth derivativeGcdDefectFeature n := by
  exact h
example (h : ∀ n : ℕ, 1 ≤ n →
    firstOccurrenceRestrictedGrowth isolatedOrDerivativeFeature n =
      firstOccurrenceRestrictedGrowth derivativeGcdDefectFeature n) :
    primorial_defect_restricted_growth_equality := by
  exact h

example (n : ℕ) (hn : 0 < n) : primorialDefect n =
    (n : ℤ) - (primorialBaseExp (primorialBaseLog n) : ℤ) := by
  simp [primorialDefect, Nat.ne_of_gt hn]

-- The full archived initial segment is finite validation, not the definition or a proof.
run_cmd do
  let expected : Array ℕ := #[
    1, 2, 2, 3, 2, 4, 2, 5, 6, 7, 2, 8, 2, 9, 10, 11, 2, 12, 2, 13, 14, 15, 2, 16, 17, 18,
    19, 20, 2, 21, 2, 22, 23, 24, 25, 26, 2, 27, 28, 29, 2, 30, 2, 31, 32, 33, 2, 34, 35,
    36, 37, 38, 2, 39, 28, 40, 41, 21, 2, 42, 2, 43, 44, 45, 46, 47, 2, 48, 49, 50, 2, 51,
    2, 52, 53, 54, 46, 55, 2, 56, 57, 58, 2, 59, 41, 60, 61, 62, 2, 63, 37, 64]
  for i in List.range expected.size do
    unless firstOccurrenceRestrictedGrowth isolatedOrDerivativeFeature (i + 1) == expected[i]! &&
        firstOccurrenceRestrictedGrowth derivativeGcdDefectFeature (i + 1) == expected[i]! do
      throwError "Archived restricted-growth initial segment mismatch at {i + 1}"

run_cmd do
  unless isolatedOrDerivativeFeature 2 == Sum.inr (1, 1) &&
      isolatedOrDerivativeFeature 4 == Sum.inl 4 &&
      derivativeGcdDefectFeature 4 == (4, 4, (1 : ℤ)) do
    throwError "The feature tags or gcd/defect components disagree with their source definitions"
