/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.Set.Density
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Dense sets with no sum a power of two (Erdős Problem 1136)

`MathlibExt.NumberTheory.PowerOfTwoSumFreeDensityErdosProblem1136Wanted.AvoidsPowerOfTwoSums`
allows equal summands, and
[`MathlibExt.NumberTheory.PowerOfTwoSumFreeDensityErdosProblem1136Wanted.powerOfTwoSumFreeLowerDensityAboveThird`](https://www.erdosproblems.com/1136)
asserts existence of such a set with lower density greater than `1/3`.
The proof uses the residues `3`, `6`, and `7` modulo `8`.
`MathlibExt.NumberTheory.PowerOfTwoSumFreeDensityErdosProblem1136Wanted.count_lower_bound`
counts three elements per complete block of eight.

## Main results

[`MathlibExt.NumberTheory.PowerOfTwoSumFreeDensityErdosProblem1136Wanted.powerOfTwoSumFreeLowerDensityAboveThird_holds`](https://www.erdosproblems.com/1136)
proves the existence assertion using an eventual partial-density bound of `17/48`.

Source: T. F. Bloom, Erdős Problems, Problem #1136, https://www.erdosproblems.com/1136 (status
PROVED (LEAN)). UnsolvedMath record UM-30007177 (`EP-1136`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.PowerOfTwoSumFreeDensityErdosProblem1136Wanted

/-- No sum `a + b` of two elements of `A` (equal elements allowed) is a power of two `2 ^ k`,
`k ≥ 0`. -/
def AvoidsPowerOfTwoSums (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ k : ℕ, a + b ≠ 2 ^ k

/-- Erdős Problem 1136: some `A ⊆ ℕ` of lower density greater than `1/3` has no two elements
(equal elements allowed) summing to a power of two. -/
def powerOfTwoSumFreeLowerDensityAboveThird : Prop :=
  ∃ A : Set ℕ, 1 / 3 < A.lowerDensity ∧ AvoidsPowerOfTwoSums A

private theorem count_lower_bound (N : ℕ) :
    3 * (N / 8) ≤ ({n : ℕ | n % 8 = 3 ∨ n % 8 = 6 ∨ n % 8 = 7} ∩ Set.Iio N).ncard := by
  let f (i : ℕ) := 8 * (i / 3) + if i % 3 = 0 then 3 else i % 3 + 5
  apply Set.le_ncard_of_inj_on_range f
  · intro i hi
    have hr := Nat.mod_lt i (by decide : 0 < 3)
    have hq : i / 3 < N / 8 := by omega
    change (f i % 8 = 3 ∨ f i % 8 = 6 ∨ f i % 8 = 7) ∧ f i < N
    dsimp [f]
    split_ifs with h
    · constructor
      · left
        omega
      · omega
    · constructor
      · right
        omega
      · omega
  · intro i hi j hj hij
    have hi' := Nat.mod_lt i (by decide : 0 < 3)
    have hj' := Nat.mod_lt j (by decide : 0 < 3)
    dsimp [f] at hij
    split_ifs at hij <;> omega

/-- **Dense sets with no two elements summing to a power of two.** Some set $A \subseteq \mathbb{N}$
of lower density $\liminf_{N \to \infty} |A \cap [0, N)|/N$ greater than $1/3$ has no two elements
(equal elements allowed) summing to a power of two $2^k$, $k \ge 0$.

It proves [the statement of Erdős Problem 1136 (dense sets with no sum a power of
two)](power-of-two-sum-free-lower-density-abov.md). As recorded in Erdős Problems, Problem #1136,
Müller (2011) settled the problem in the affirmative, with density 1/2 (not proved here), which is
best possible.

Source: T. F. Bloom, Erdős Problems, Problem #1136, https://www.erdosproblems.com/1136, which
records the resolution by H. Müller, Über ein additiv-zahlentheoretisches Problem von P. Erdős,
Mitt. Math. Ges. Hamburg (2011), 75-78. -/
public theorem powerOfTwoSumFreeLowerDensityAboveThird_holds :
    powerOfTwoSumFreeLowerDensityAboveThird := by
  let A : Set ℕ := {n | n % 8 = 3 ∨ n % 8 = 6 ∨ n % 8 = 7}
  refine ⟨A, ?_, ?_⟩
  · have hbound : (17 / 48 : ℝ) ≤ A.lowerDensity := by
      apply Filter.le_liminf_of_le
        (Filter.isCoboundedUnder_ge_of_le Filter.atTop
          (fun N => Set.partialDensity_le_one A Set.univ N))
      filter_upwards [Filter.eventually_ge_atTop 144] with N hN
      have hc : 3 * (N / 8) ≤ (A ∩ Set.Iio N).ncard := count_lower_bound N
      have hnum : 17 * N ≤ 48 * (A ∩ Set.Iio N).ncard := by omega
      have hreal : (17 : ℝ) * N ≤ 48 * ((A ∩ Set.Iio N).ncard : ℝ) := by
        exact_mod_cast hnum
      have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]
      apply (le_div_iff₀ hpos).2
      linarith
    exact lt_of_lt_of_le (by norm_num) hbound
  · intro a ha b hb k heq
    change a % 8 = 3 ∨ a % 8 = 6 ∨ a % 8 = 7 at ha
    change b % 8 = 3 ∨ b % 8 = 6 ∨ b % 8 = 7 at hb
    by_cases hk : 3 ≤ k
    · have hd : 8 ∣ 2 ^ k := by
        simpa using Nat.pow_dvd_pow 2 hk
      have hm := Nat.mod_eq_zero_of_dvd hd
      rw [← heq, Nat.add_mod] at hm
      omega
    · interval_cases k <;> norm_num at heq <;> omega

end MathlibExt.NumberTheory.PowerOfTwoSumFreeDensityErdosProblem1136Wanted
