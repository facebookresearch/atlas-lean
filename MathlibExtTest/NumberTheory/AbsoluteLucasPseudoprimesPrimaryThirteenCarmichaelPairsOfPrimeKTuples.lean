/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesPrimaryThirteenCarmichaelPairsOfPrimeKTuples
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the thirteen-Carmichael prime-quadruple construction

The concrete parameters zero and nineteen exercise both primary products, their ordered
Jacobi signs, and the secondary product. Infinitude gives arbitrarily large simultaneous
prime parameters.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Theorem 9 (`integers-2026-A102-thm-9`).
-/

namespace MathlibExtTest.NumberTheory.AbsoluteLucasPseudoprimesPrimaryThirteenCarmichaelPairsOfPrimeKTuples

open MetaMathlibExt

example
    (hk : ∀ l : List (ℤ × ℤ), (∀ ab ∈ l, 1 ≤ ab.1) →
      (∀ ℓ : ℕ, ℓ.Prime → ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ (l.map fun ab => ab.1 * x + ab.2).prod) →
      {x : ℕ | ∀ ab ∈ l,
        0 < ab.1 * (x : ℤ) + ab.2 ∧ (ab.1 * (x : ℤ) + ab.2).natAbs.Prime}.Infinite) :
    IsPrimaryDCarmichael 13 15748561 ∧
    IsPrimaryDCarmichael 13 15786647 ∧
    (15748561 : ℕ).primeFactorsList.map (fun p => jacobiSym 13 p) = [-1, 1, -1] ∧
    (15786647 : ℕ).primeFactorsList.map (fun p => jacobiSym 13 p) = [-1, 1, 1] ∧
    IsSecondaryDCarmichael 13 13055557069 := by
  have h := (primaryThirteenCarmichael_pairs_of_primeKTuples hk).1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa only [Nat.reduceMul, Nat.reduceAdd] using h

example
    (hk : ∀ l : List (ℤ × ℤ), (∀ ab ∈ l, 1 ≤ ab.1) →
      (∀ ℓ : ℕ, ℓ.Prime → ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ (l.map fun ab => ab.1 * x + ab.2).prod) →
      {x : ℕ | ∀ ab ∈ l,
        0 < ab.1 * (x : ℤ) + ab.2 ∧ (ab.1 * (x : ℤ) + ab.2).natAbs.Prime}.Infinite) :
    IsPrimaryDCarmichael 13 25506533881 ∧
    IsPrimaryDCarmichael 13 25511782679 ∧
    (25506533881 : ℕ).primeFactorsList.map (fun p => jacobiSym 13 p) = [-1, 1, -1] ∧
    (25511782679 : ℕ).primeFactorsList.map (fun p => jacobiSym 13 p) = [-1, 1, 1] ∧
    IsSecondaryDCarmichael 13 247949015857201 := by
  have h := (primaryThirteenCarmichael_pairs_of_primeKTuples hk).1 19
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa only [Nat.reduceMul, Nat.reduceAdd] using h

example
    (hk : ∀ l : List (ℤ × ℤ), (∀ ab ∈ l, 1 ≤ ab.1) →
      (∀ ℓ : ℕ, ℓ.Prime → ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ (l.map fun ab => ab.1 * x + ab.2).prod) →
      {x : ℕ | ∀ ab ∈ l,
        0 < ab.1 * (x : ℤ) + ab.2 ∧ (ab.1 * (x : ℤ) + ab.2).natAbs.Prime}.Infinite) (B : ℕ) :
    ∃ x : ℕ, B < x ∧
      (78 * x + 137).Prime ∧ (78 * x + 139).Prime ∧
      (468 * x + 827).Prime ∧ (468 * x + 829).Prime := by
  obtain ⟨x, hx, hBx⟩ := (primaryThirteenCarmichael_pairs_of_primeKTuples hk).2.exists_gt B
  exact ⟨x, hBx, hx⟩

end MathlibExtTest.NumberTheory.AbsoluteLucasPseudoprimesPrimaryThirteenCarmichaelPairsOfPrimeKTuples
