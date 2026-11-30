/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.PrimeInterval.Breusch

/-!
# Nagura's theorem on primes in short intervals

For every real $x \ge 25$, there is a prime $p$ with $x < p < 6x/5$.
The proof uses the stronger interval bound from Breusch for $x \ge 48$ and
checks explicit prime witnesses on successive half-open intervals for $25 \le x < 48$.

## References

* Jitsuro Nagura, *On The Interval Containing At Least One Prime Number*,
  Proceedings of the Japan Academy 28 (1952), 177–181, Theorem on p. 180 (case $n = 5$).
  https://doi.org/10.3792/pja/1195570997
* Robert Breusch, *Zur Verallgemeinerung des Bertrandschen Postulates, daß zwischen x und 2x
  stets Primzahlen liegen*, Mathematische Zeitschrift 34 (1932), 505–526, conclusion on p. 515.
  https://doi.org/10.1007/BF01180606
  Used via `MathlibExt.NumberTheory.BreuschWanted.breusch_prime_interval` from
  `MathlibExt.NumberTheory.PrimeInterval.Breusch`.
-/

namespace MathlibExt.NumberTheory.NaguraPrimeGapWanted

/-- **Nagura's theorem:** for `x ≥ 25` there is a prime `p` with `x < p < 6x / 5`.

Source: J. Nagura, On the interval containing at least one prime number,
Proc. Japan Acad. 28 (1952), 177–181, Theorem on p. 180 (case $n = 5$).
-/
public theorem nagura_prime_gap :
    ∀ x : ℝ, 25 ≤ x →
      ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) < 6 * x / 5 := by
  intro x hx
  by_cases h48 : 48 ≤ x
  · obtain ⟨p, hp, hl, hu⟩ := BreuschWanted.breusch_prime_interval x h48
    exact ⟨p, hp, hl, by linarith only [h48, hu]⟩
  · -- On each half-open interval, take the next prime as the witness.
    by_cases h29 : x < 29
    · exact ⟨29, by norm_num, by simpa using h29, by norm_num; linarith only [hx]⟩
    by_cases h31 : x < 31
    · exact ⟨31, by norm_num, by simpa using h31, by norm_num; linarith only [h29]⟩
    by_cases h37 : x < 37
    · exact ⟨37, by norm_num, by simpa using h37, by norm_num; linarith only [h31]⟩
    by_cases h41 : x < 41
    · exact ⟨41, by norm_num, by simpa using h41, by norm_num; linarith only [h37]⟩
    by_cases h43 : x < 43
    · exact ⟨43, by norm_num, by simpa using h43, by norm_num; linarith only [h41]⟩
    by_cases h47 : x < 47
    · exact ⟨47, by norm_num, by simpa using h47, by norm_num; linarith only [h43]⟩
    exact ⟨53, by norm_num, by norm_num; linarith only [h48],
      by norm_num; linarith only [h47]⟩

end MathlibExt.NumberTheory.NaguraPrimeGapWanted
