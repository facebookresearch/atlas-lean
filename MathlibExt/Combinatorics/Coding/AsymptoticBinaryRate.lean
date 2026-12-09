/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ComparatorChallenges/B_BinaryCodes.lean` (OpenAI, `openai/ten-proofs` at `94bc0feb`):
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0
(https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/LICENSE).
Authors: OpenAI (no individual authors are named in the source).
Adapted portions: the formulas in `codeNumber`, `binaryRate`, `classicalRate`,
`classicalRate_eq_logb`, and `asymptotic_binary_code_rate_and_classical_rate`.
-/

module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Pairwise
public import Mathlib.Data.Finset.Powerset
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Order.LiminfLimsup
import Mathlib.Data.Fintype.BigOperators

/-!
# Asymptotic binary code rate and the classical first comparison rate

For natural `n` and `d`, `A(n,d)` is the maximum size of a length-`n` binary code whose
*distinct* words have Hamming distance at least `d`. A singleton qualifies and there are
`2 ^ n` words in all. The asymptotic rate takes the limsup of `log₂ A(n, ⌈δ n⌉₊) / n`, with
natural ceilings and with the `n = 0` term irrelevant. For `0 < δ < 1/2`, the first comparison
rate is binary entropy in bits at `1/2 - √(δ * (1 - δ))`. The comparison formula is defined on
all reals by Mathlib's total operations.

## References

* OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*,
  [`ComparatorChallenges/B_BinaryCodes.lean`, lines 11–53](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_BinaryCodes.lean#L11-L53).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.AsymptoticBinaryRate

open Filter

/-- **Binary code number.** For natural `n` and `d`, `A(n,d)` is the maximum cardinality of a
subset of the length-`n` Boolean words in which every pair of distinct words has Hamming distance
at least `d`. Empty codes and singletons satisfy this condition vacuously, even for `n = 0` or
`d > n`.

Source: OpenAI, `ComparatorChallenges/B_BinaryCodes.lean`, lines 11–23 and 35–40. -/
def codeNumber (n d : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Bool)).powerset.filter fun (C : Finset (Fin n → Bool)) ↦
    (C : Set (Fin n → Bool)).Pairwise fun x y ↦ d ≤ hammingDist x y).sup Finset.card

/-- **The binary code number is attained.** `A(n,d)` is the greatest of the sizes of length-`n`
binary codes with Hamming distance at least `d` between distinct words. -/
theorem isGreatest_codeNumber (n d : ℕ) :
    IsGreatest {m | ∃ C : Finset (Fin n → Bool),
      (C : Set (Fin n → Bool)).Pairwise (fun x y ↦ d ≤ hammingDist x y) ∧ C.card = m}
      (codeNumber n d) := by
  let codes :=
    (Finset.univ : Finset (Fin n → Bool)).powerset.filter fun (C : Finset (Fin n → Bool)) ↦
      (C : Set (Fin n → Bool)).Pairwise fun x y ↦ d ≤ hammingDist x y
  have mem_codes {C : Finset (Fin n → Bool)} :
      C ∈ codes ↔ (C : Set (Fin n → Bool)).Pairwise fun x y ↦ d ≤ hammingDist x y := by
    simp [codes]
  have hEmpty : (∅ : Finset (Fin n → Bool)) ∈ codes := by
    rw [mem_codes, Finset.coe_empty]
    exact Set.pairwise_empty _
  obtain ⟨C, hC, hcard⟩ := Finset.exists_mem_eq_sup codes ⟨∅, hEmpty⟩ Finset.card
  refine ⟨⟨C, mem_codes.mp hC, hcard.symm⟩, ?_⟩
  rintro _ ⟨D, hD, rfl⟩
  exact Finset.le_sup (f := Finset.card) (mem_codes.mpr hD)

/-- **Elementary bounds on the binary code number.** For all natural `n` and `d`,
`1 ≤ A(n,d) ≤ 2 ^ n`: a singleton always qualifies, and every code is a subset of the Boolean
words. -/
theorem codeNumber_bounds (n d : ℕ) : 1 ≤ codeNumber n d ∧ codeNumber n d ≤ 2 ^ n := by
  have h := isGreatest_codeNumber n d
  constructor
  · apply h.2
    refine ⟨{fun _ ↦ false}, ?_, Finset.card_singleton _⟩
    rw [Finset.coe_singleton]
    exact Set.pairwise_singleton _ _
  · obtain ⟨C, _, hcard⟩ := h.1
    rw [← hcard]
    simpa [Fintype.card_fun] using C.card_le_univ

/-- **Asymptotic binary code rate.** For a real `δ`, `R(δ)` is the limsup as natural `n` tends to
infinity of `log₂ A(n, ⌈δ n⌉₊) / n`. The natural ceiling is the least natural number at least
`δ n`, so it is zero when `δ n ≤ 0`. Division by zero gives the `n = 0` term value zero; deleting
that term does not affect the limsup.

Source: OpenAI, `ComparatorChallenges/B_BinaryCodes.lean`, lines 48–53. -/
noncomputable def binaryRate (δ : ℝ) : ℝ :=
  limsup (fun n : ℕ ↦ Real.logb 2 (codeNumber n ⌈δ * (n : ℝ)⌉₊ : ℝ) / (n : ℝ)) atTop

/-- **Asymptotic rate over positive lengths.** Starting the sequence for `R(δ)` at length one
instead of zero does not change its limsup. -/
theorem binaryRate_eq_limsup_succ (δ : ℝ) :
    binaryRate δ = limsup (fun n : ℕ ↦
      Real.logb 2 (codeNumber (n + 1) ⌈δ * ((n + 1 : ℕ) : ℝ)⌉₊ : ℝ) /
        ((n + 1 : ℕ) : ℝ)) atTop := by
  conv_lhs => rw [binaryRate, ← map_add_atTop_eq_nat 1, ← limsup_comp]
  rfl

/-- **Classical first comparison rate.** For `0 < δ < 1/2`, `R₁(δ)` is the binary entropy in bits
at `u = 1/2 - √(δ (1 - δ))`, with `0 log₂ 0 = 0`. The function is defined for all real `δ` using
Mathlib's total real square root and logarithm, and divides the natural-log entropy by `log 2`.

Source: OpenAI, `ComparatorChallenges/B_BinaryCodes.lean`, lines 25–27 and 42–46. -/
noncomputable def classicalRate (δ : ℝ) : ℝ :=
  Real.binEntropy (1 / 2 - Real.sqrt (δ * (1 - δ))) / Real.log 2

/-- **Classical comparison rate in base-two logarithms.** For real `δ`, writing
`u = 1/2 - √(δ (1 - δ))`, the formula is `−u log₂ u − (1 − u) log₂ (1 − u)` with the total
real logarithm (`log₂ 0 = 0`). -/
theorem classicalRate_eq_logb (δ : ℝ) :
    let u : ℝ := 1 / 2 - Real.sqrt (δ * (1 - δ))
    classicalRate δ = -(u * Real.logb 2 u) - (1 - u) * Real.logb 2 (1 - u) := by
  simp only [classicalRate, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog_eq_neg, ← Real.log_div_log, add_div, neg_div, mul_div_assoc, sub_eq_add_neg]

/-- **Asymptotic binary code rate and the classical first comparison rate.**
`codeNumber n d` is the largest cardinality of a set of length-`n` Boolean words whose
distinct pairs have Hamming distance at least `d`. For real `δ`, `binaryRate δ` is the
limsup of `log₂ A(n, ⌈δ n⌉₊) / n`, using the natural ceiling. For `0 < δ < 1/2`,
`classicalRate δ` is binary entropy in bits at `u = 1/2 - √(δ(1-δ))`, with
`0 log₂ 0 = 0` as supplied by the total real logarithm. These specifications reuse the
existing code number and rates.

Source: OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*,
[`ComparatorChallenges/B_BinaryCodes.lean`, lines 11–53](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_BinaryCodes.lean#L11-L53). -/
theorem asymptotic_binary_code_rate_and_classical_rate :
    (∀ n d : ℕ,
      IsGreatest {m | ∃ C : Finset (Fin n → Bool),
        (C : Set (Fin n → Bool)).Pairwise (fun x y ↦ d ≤ hammingDist x y) ∧ C.card = m}
        (codeNumber n d)) ∧
    (∀ δ : ℝ,
      binaryRate δ = Filter.limsup (fun n : ℕ ↦
        Real.logb 2 (codeNumber n (Nat.ceil (δ * (n : ℝ))) : ℝ) / (n : ℝ))
        Filter.atTop) ∧
    (∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      let u : ℝ := 1 / 2 - Real.sqrt (δ * (1 - δ))
      classicalRate δ = -(u * Real.logb 2 u) - (1 - u) * Real.logb 2 (1 - u)) :=
  ⟨isGreatest_codeNumber, fun _ => rfl, fun δ _ _ => classicalRate_eq_logb δ⟩

end MathlibExt.Combinatorics.Coding.AsymptoticBinaryRate
