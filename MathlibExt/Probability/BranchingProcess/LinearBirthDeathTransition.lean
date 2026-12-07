/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath

import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Transition probabilities of the linear birth–death process

In the linear birth–death process every individual independently gives birth at rate `b ≥ 0` and
dies at rate `d ≥ 0`. Started from `x` individuals, the population is the union of the `x`
founders' families, which evolve independently, each with Kendall's law
`MathlibExt.Probability.LinearBirthDeath.prob b d t` from one individual. So the probability
`p(x → y, t)` of having `y` individuals at time `t` is the `x`-fold convolution of Kendall's law
(`transitionProb`), with `p(x → 0, t) = α(t)^x`, where `α(t)` is Kendall's extinction probability,
and mean `x e^{(b-d)t}`.

## Main definitions

* `transitionProb b d t x y`: `p(x → y, t)`.
* `conditionedSize b d t x`: `Ñ(t) = x e^{(b-d)t} / (1 - p(x → 0, t))`, the expected size at
  time `t` given survival (Eq. (2)).

## Main results

* `transitionProb_one_left`, `transitionProb_zero_right`: `p(1 → ·, t)` is Kendall's law and
  `p(x → 0, t) = α(t)^x`.
* `transitionProb_one_zero_of_ne`, `transitionProb_one_succ_of_ne`,
  `transitionProb_one_zero_balanced`, `transitionProb_one_succ_balanced`: the closed forms of
  `p(1 → 0, t)` and `p(1 → n + 1, t)` for `b ≠ d` and for `b = d`.
* `transitionProb_nonneg`, `hasSum_transitionProb`, `hasSum_mul_transitionProb`: for `0 ≤ b`,
  `0 ≤ d`, `0 ≤ t`, `p(x → ·, t)` is a probability law on `ℕ` with mean `x e^{(b-d)t}`.
* `hasSum_mul_transitionProb_div`: `Ñ(t)` is the mean of `p(x → ·, t)` given a positive size.
* `hasSum_transitionProb_succ`, `transitionProb_zero_right_lt_one`: `∑_{k ≥ 1} p(x → k, t)
  = 1 - p(x → 0, t)`, which is positive for `x ≥ 1`.
* `extinctionProb_mem_Ico`: `α(t) ∈ [0, 1)`, from `MathlibExt.Probability.LinearBirthDeath`'s
  `extinctionProb_nonneg` and `one_sub_extinctionProb_pos`.

## Scope

As in `MathlibExt.Probability.LinearBirthDeath`, the Markov chain is not constructed: the
convolution is the law that the branching property gives, taken here as the definition.

## References

* D. G. Kendall, *On the generalized "birth-and-death" process*, Ann. Math. Statist. 19 (1948),
  1–15.
* N. T. J. Bailey, *The Elements of Stochastic Processes with Applications to the Natural
  Sciences*, Wiley (1964), ch. 8.
* A. Stein and B. Werner, *On the patterns of genetic intra-tumor heterogeneity before and after
  treatment*, Genetics 230 (2025), iyaf101, <https://doi.org/10.1093/genetics/iyaf101>,
  PMCID PMC12341898: Theoretical framework, Eq. (1), Materials and methods.
-/

@[expose] public section

open Real

namespace MathlibExt.Probability.LinearBirthDeath

/-- **Transition probabilities of the linear birth–death process.** `transitionProb b d t x y`
is `p(x → y, t)`, the probability that a linear birth–death population with per-capita birth
rate `b` and death rate `d` has `y` individuals at time `t` when it has `x` individuals at time
`0`. The families of the `x` founders evolve independently, each with Kendall's law
`MathlibExt.Probability.LinearBirthDeath.prob b d t` from one individual, so `p(x → ·, t)` is the
`x`-fold convolution of that law: `p(0 → y, t)` is `1` for `y = 0` and `0` otherwise, and
`p(x + 1 → y, t) = ∑_{i + j = y} p(1 → i, t) p(x → j, t)`. Meaningful for `0 ≤ b`, `0 ≤ d`,
`0 ≤ t` (`hasSum_transitionProb`).

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Theoretical framework
(`p(a → n, t)`, Eq. (1)); D. G. Kendall (1948). -/
noncomputable def transitionProb (b d t : ℝ) : ℕ → ℕ → ℝ
  | 0, y => if y = 0 then 1 else 0
  | x + 1, y => ∑ ij ∈ Finset.antidiagonal y, prob b d t ij.1 * transitionProb b d t x ij.2

/-- **From one individual.** `p(1 → y, t)` is Kendall's law `prob b d t y`.

Source: D. G. Kendall (1948); A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898,
Materials and methods (the exact law from one cell). -/
theorem transitionProb_one_left (b d t : ℝ) (y : ℕ) :
    transitionProb b d t 1 y = prob b d t y := by
  simp only [transitionProb, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (y, 0)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have : j ≠ 0 := by
      rintro rfl
      exact hne (by simp_all)
    simp [this]
  · simp

/-- **Extinction from `x` individuals (Eq. (1)).** `p(x → 0, t) = α(t)^x`, where
`α(t) = p(1 → 0, t)` is Kendall's extinction probability
`MathlibExt.Probability.LinearBirthDeath.extinctionProb b d t`.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Eq. (1). -/
theorem transitionProb_zero_right (b d t : ℝ) (x : ℕ) :
    transitionProb b d t x 0 = extinctionProb b d t ^ x := by
  induction x with
  | zero => simp [transitionProb]
  | succ x ih => simp [transitionProb, ih, prob, pow_succ, mul_comm]

/-- **Extinction from one individual.** The probability of extinction by time `t` from one
individual is Kendall's `p(1 → 0, t) = α(t)`.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Eq. (1). -/
theorem transitionProb_one_zero (b d t : ℝ) :
    transitionProb b d t 1 0 = extinctionProb b d t := by
  simp [transitionProb_one_left, prob]

variable {b d t : ℝ}

/-- **Extinction from one cell, `b ≠ d` (Eq. (1)).** With `E = e^{(b-d)t}`,
`p(1 → 0, t) = α(t) = d (E - 1) / (b E - d)`.

Source: D. G. Kendall (1948); A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898,
Eq. (1). -/
theorem transitionProb_one_zero_of_ne (h : b ≠ d) :
    transitionProb b d t 1 0 = d * (exp ((b - d) * t) - 1) / (b * exp ((b - d) * t) - d) := by
  simp [transitionProb_one_zero, extinctionProb, h]

/-- **Kendall's law from one cell, `b ≠ d`.** With `E = e^{(b-d)t}`, for `0 ≤ b` and `0 ≤ t`,
`p(1 → n + 1, t) = (b - d)² E (b (E - 1))^n / (b E - d)^{n+2}`.

Source: D. G. Kendall (1948); N. T. J. Bailey (1964), ch. 8, the exact law from one cell used by
A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Materials and methods. -/
theorem transitionProb_one_succ_of_ne (hb : 0 ≤ b) (ht : 0 ≤ t) (h : b ≠ d) (n : ℕ) :
    transitionProb b d t 1 (n + 1) = (b - d) ^ 2 * exp ((b - d) * t) *
      (b * (exp ((b - d) * t) - 1)) ^ n / (b * exp ((b - d) * t) - d) ^ (n + 2) := by
  have hD := denom_ne_zero hb ht h
  rw [transitionProb_one_left]
  simp only [prob]
  rw [one_sub_extinctionProb_of_ne hb ht h, one_sub_geomRatio_of_ne hb ht h]
  simp only [geomRatio, h, ↓reduceIte]
  rw [div_pow]
  field_simp
  ring

/-- **Extinction from one cell, balanced rates `b = d` (Eq. (1)).** Kendall's extinction
probability for `b = d` is `p(1 → 0, t) = α(t) = b t / (1 + b t)`. Stein and Werner's Eq. (1)
prints the misprint `b t / (1 - b t)` for `b = d`; Kendall (1948) and their own Eqs. (13) and
(21) use `b t / (1 + b t)`.

Source: D. G. Kendall (1948); N. T. J. Bailey (1964), ch. 8; A. Stein and B. Werner, Genetics 230
(2025) iyaf101, PMC12341898, Eqs. (1), (13) and (21). -/
theorem transitionProb_one_zero_balanced (b t : ℝ) :
    transitionProb b b t 1 0 = b * t / (1 + b * t) := by
  simp [transitionProb_one_zero, extinctionProb]

/-- **Kendall's law from one cell, balanced rates `b = d`.** When `1 + b t ≠ 0` (for instance
`b, t ≥ 0`), `p(1 → n + 1, t) = (b t)^n / (1 + b t)^{n+2}`.

Source: D. G. Kendall (1948); N. T. J. Bailey (1964), ch. 8, the exact law from one cell used by
A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Materials and methods. -/
theorem transitionProb_one_succ_balanced (b t : ℝ) (h : 1 + b * t ≠ 0) (n : ℕ) :
    transitionProb b b t 1 (n + 1) = (b * t) ^ n / (1 + b * t) ^ (n + 2) := by
  rw [transitionProb_one_left]
  simp only [prob, extinctionProb, geomRatio, ↓reduceIte]
  rw [div_pow]
  field_simp
  ring

/-- **The extinction probability lies in `[0, 1)`.** Kendall's extinction probability satisfies
`0 ≤ α(t) < 1` for `0 ≤ b`, `0 ≤ d` and `0 ≤ t`. -/
theorem extinctionProb_mem_Ico (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    extinctionProb b d t ∈ Set.Ico 0 1 :=
  ⟨extinctionProb_nonneg hb hd ht, sub_pos.1 (one_sub_extinctionProb_pos hb hd ht)⟩

/-- **The transition probabilities are nonnegative:** `0 ≤ p(x → y, t)` for `0 ≤ b`, `0 ≤ d`
and `0 ≤ t`. -/
theorem transitionProb_nonneg (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t) (x y : ℕ) :
    0 ≤ transitionProb b d t x y := by
  induction x generalizing y with
  | zero => simp only [transitionProb]; split_ifs <;> norm_num
  | succ x ih =>
    exact Finset.sum_nonneg fun ij _ ↦ mul_nonneg (prob_nonneg hb hd ht _) (ih _)

/-- **Extinction is not certain at a finite time.** For `0 ≤ b`, `0 ≤ d`, `0 ≤ t` and `x ≥ 1`
individuals at time `0`, `p(x → 0, t) < 1`. -/
theorem transitionProb_zero_right_lt_one (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t) {x : ℕ}
    (hx : x ≠ 0) : transitionProb b d t x 0 < 1 := by
  obtain ⟨h0, h1⟩ := extinctionProb_mem_Ico hb hd ht
  rw [transitionProb_zero_right]
  exact pow_lt_one₀ h0 h1 hx

/-- Convolution of two summable nonnegative sequences on `ℕ` (Cauchy product). -/
private lemma hasSum_antidiagonal {f g : ℕ → ℝ} {a c : ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hg0 : ∀ n, 0 ≤ g n) (hf : HasSum f a) (hg : HasSum g c) :
    HasSum (fun n ↦ ∑ ij ∈ Finset.antidiagonal n, f ij.1 * g ij.2) (a * c) := by
  have hfg : Summable fun x : ℕ × ℕ ↦ f x.1 * g x.2 :=
    hf.summable.mul_of_nonneg hg.summable hf0 hg0
  have h := hf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.summable hfg
  rw [hf.tsum_eq, hg.tsum_eq] at h
  rw [h]
  exact (summable_sum_mul_antidiagonal_of_summable_mul hfg).hasSum

/-- **The transition probabilities form a probability law on `ℕ`:** `∑_y p(x → y, t) = 1` for
`0 ≤ b`, `0 ≤ d`, `0 ≤ t`. -/
theorem hasSum_transitionProb (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t) (x : ℕ) :
    HasSum (transitionProb b d t x) 1 := by
  induction x with
  | zero =>
    simpa [transitionProb] using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  | succ x ih =>
    have h := hasSum_antidiagonal (prob_nonneg hb hd ht) (transitionProb_nonneg hb hd ht x)
      (hasSum_prob hb hd ht) ih
    rw [one_mul] at h
    exact h

/-- **The mean of the transition law:** `∑_y y p(x → y, t) = x e^{(b-d)t}` for `0 ≤ b`, `0 ≤ d`,
`0 ≤ t`.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, after Eq. (2)
(`N(t) = a e^{(b-d)t}`); D. G. Kendall (1948). -/
theorem hasSum_mul_transitionProb (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t) (x : ℕ) :
    HasSum (fun y : ℕ ↦ (y : ℝ) * transitionProb b d t x y) (x * exp ((b - d) * t)) := by
  induction x with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    refine (hasSum_zero).congr_fun fun y ↦ ?_
    simp only [transitionProb]
    split_ifs with h <;> simp [h]
  | succ x ih =>
    have h1 := hasSum_antidiagonal (f := fun i ↦ (i : ℝ) * prob b d t i)
      (fun i ↦ mul_nonneg (Nat.cast_nonneg i) (prob_nonneg hb hd ht i))
      (transitionProb_nonneg hb hd ht x) (hasSum_mul_prob hb hd ht)
      (hasSum_transitionProb hb hd ht x)
    have h2 := hasSum_antidiagonal (g := fun j ↦ (j : ℝ) * transitionProb b d t x j)
      (prob_nonneg hb hd ht)
      (fun j ↦ mul_nonneg (Nat.cast_nonneg j) (transitionProb_nonneg hb hd ht x j))
      (hasSum_prob hb hd ht) ih
    convert h1.add h2 using 1
    · funext y
      simp only [transitionProb, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      rw [← hij]
      push_cast
      ring
    · push_cast
      ring

/-- **The expected size given survival (Eq. (2)).** `Ñ(t) = x e^{(b-d)t} / (1 - p(x → 0, t))`,
which for `0 ≤ b`, `0 ≤ d`, `0 ≤ t` is the expected size at time `t` of a linear birth–death
population started from `x` individuals, conditioned on survival to time `t`
(`hasSum_mul_transitionProb_div`). It is `0` for `x = 0`.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Eq. (2). -/
noncomputable def conditionedSize (b d t : ℝ) (x : ℕ) : ℝ :=
  x * exp ((b - d) * t) / (1 - transitionProb b d t x 0)

/-- **The conditioned size is the mean size given survival:** for `0 ≤ b`, `0 ≤ d`, `0 ≤ t`,
`∑_{y ≥ 1} y p(x → y, t) / (1 - p(x → 0, t)) = Ñ(t)`.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Eq. (2). -/
theorem hasSum_mul_transitionProb_div (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t) (x : ℕ) :
    HasSum (fun y : ℕ ↦ ((y + 1 : ℕ) : ℝ) * transitionProb b d t x (y + 1) /
      (1 - transitionProb b d t x 0)) (conditionedSize b d t x) := by
  have h := (hasSum_nat_add_iff' 1).2 (hasSum_mul_transitionProb hb hd ht x)
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] at h
  exact h.div_const _

/-- **Survival from `x` individuals.** `∑_{k ≥ 1} p(x → k, t) = 1 - p(x → 0, t)` for `0 ≤ b`,
`0 ≤ d`, `0 ≤ t`.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, after Theorem 2
(summing the spectrum over `k` gives the burden). -/
theorem hasSum_transitionProb_succ (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t) (x : ℕ) :
    HasSum (fun k : ℕ ↦ transitionProb b d t x (k + 1)) (1 - transitionProb b d t x 0) := by
  have h := (hasSum_nat_add_iff' 1).2 (hasSum_transitionProb hb hd ht x)
  simpa using h

end MathlibExt.Probability.LinearBirthDeath
