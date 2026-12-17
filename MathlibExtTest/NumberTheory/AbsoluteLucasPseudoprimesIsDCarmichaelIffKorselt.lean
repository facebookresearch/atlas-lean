/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesIsDCarmichaelIffKorselt
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Simproc.Factors

/-!
# Tests for Williams' Korselt criterion for $D$-Carmichael numbers

* For $D = 1$ every Jacobi symbol is $1$, and the criterion is Korselt's: the Carmichael number
  $561 = 3 \cdot 11 \cdot 17$ is a $1$-Carmichael number.
* Ballot's example: $377 = 13 \cdot 29$ is not a $5$-Carmichael number, since
  $\left(\frac{5}{377}\right) = -1$ and $29 - \left(\frac{5}{29}\right) = 28$ does not divide
  $378$.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Theorem 1 (`integers-2026-A102-thm-1`) and the example `n = 377` after it.
-/

namespace MathlibExtTest.NumberTheory.AbsoluteLucasPseudoprimesIsDCarmichaelIffKorselt

open MetaMathlibExt

private theorem primeFactors_561 : Nat.primeFactors 561 = {3, 11, 17} := by
  rw [← Nat.toFinset_factors]
  simp only [Nat.primeFactorsList_ofNat]
  decide

/-- The Carmichael number `561 = 3 · 11 · 17` is a `1`-Carmichael number. -/
example : IsDCarmichael 1 561 := by
  refine (isDCarmichael_iff_korselt (Or.inr rfl) (by decide) (by norm_num) (by norm_num)
    isCoprime_one_left).mpr ⟨?_, ?_⟩
  · rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]
    simp only [Nat.primeFactorsList_ofNat]
    decide
  · rw [primeFactors_561]
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num [jacobiSym.one_left]

/-- `377 = 13 · 29` is not a `5`-Carmichael number: `29 - (5 | 29) = 28` does not divide
`377 - (5 | 377) = 378`. -/
example : ¬ IsDCarmichael 5 377 := by
  intro h
  have hc : IsCoprime (5 : ℤ) (377 : ℕ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    rfl
  have h29 : 29 ∈ Nat.primeFactors 377 := by
    rw [Nat.mem_primeFactors]
    exact ⟨by norm_num, ⟨13, by norm_num⟩, by norm_num⟩
  have hdiv := ((isDCarmichael_iff_korselt (Or.inr rfl) (by decide) (by norm_num) (by norm_num)
    hc).mp h).2 29 h29
  have h5 : jacobiSym 5 29 = 1 := by norm_num
  have h377 : jacobiSym 5 377 = -1 := by norm_num
  rw [h5, h377] at hdiv
  norm_num at hdiv

end MathlibExtTest.NumberTheory.AbsoluteLucasPseudoprimesIsDCarmichaelIffKorselt
