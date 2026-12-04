/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PoissonConvergenceCore
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# The Poisson limit of binomial point probabilities

Let `N n` be numbers of trials and `p n ∈ [0, 1]` success probabilities with `p n → 0` and
`N n · p n → r` as `n → ∞`. Then for every natural number `k` the binomial probability
`C(N n, k) (p n)ᵏ (1 - p n)^(N n - k)` of exactly `k` successes tends to the Poisson probability
`e^{-r} rᵏ / k!`. The binomial law is Mathlib's `binomial`, the law of the number of successes
among independent trials with a common success probability; the proof specializes the analytic
core `elem_symm_poly_tendsto_poisson` to rows with equal entries. Mathlib's
`ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop` is the special case `N n = n`.

## Main results

* `tendsto_binomial_real_singleton_poisson`.

## References

* M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
  variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Methods, Proof of
  Theorem 3.
* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed.,
  Wiley (1968), Chapter VI, Section 5.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal unitInterval

namespace ProbabilityTheory

/-- **Poisson limit of binomial point probabilities.** Let `N n` be natural numbers and
`p n ∈ [0, 1]` such that `p n → 0` and `N n · p n → r` as `n → ∞`, for a rate `r ≥ 0`. Then for
every natural number `k`, the probability `C(N n, k) (p n)ᵏ (1 - p n)^(N n - k)` that the
binomial law with `N n` trials and success probability `p n` gives to `k` tends to the Poisson
probability `e^{-r} rᵏ / k!`. Mathlib's
`ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop` is the special case `N n = n`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Methods, Proof of Theorem 3
(the standard binomial limiting argument, after W. Feller, *An Introduction to Probability
Theory and Its Applications*, Vol. I, 3rd ed., Wiley (1968), Chapter VI, Section 5). -/
theorem tendsto_binomial_real_singleton_poisson {N : ℕ → ℕ} {p : ℕ → I} {r : ℝ≥0}
    (hp : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 0))
    (hNp : Tendsto (fun n => (N n : ℝ) * p n) atTop (𝓝 r)) (k : ℕ) :
    Tendsto (fun n => (binomial (N n) (p n)).real {k}) atTop
      (𝓝 ((poissonMeasure r).real {k})) := by
  have hsum : ∀ n, ∑ _i : Fin (N n), (p n : ℝ) = (N n : ℝ) * p n := fun n => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcore := elem_symm_poly_tendsto_poisson (k := N) (p := fun n _ => (p n : ℝ)) (lam := r)
    (fun n _ => (p n).2.1)
    (fun ε hε => (hp.eventually (gt_mem_nhds hε)).mono fun n hn _ => hn)
    (by simpa only [hsum] using hNp) k
  rw [poissonMeasure_real_singleton]
  refine hcore.congr fun n => ?_
  rw [binomial_real_singleton]
  have hterm : ∀ A ∈ (Finset.univ : Finset (Fin (N n))).powersetCard k,
      (∏ _i ∈ A, (p n : ℝ)) * ∏ _i ∈ Finset.univ \ A, (1 - (p n : ℝ))
        = (p n : ℝ) ^ k * (1 - (p n : ℝ)) ^ (N n - k) := by
    intro A hA
    rw [Finset.mem_powersetCard] at hA
    rw [Finset.prod_const, Finset.prod_const, hA.2, Finset.card_univ_sdiff, Fintype.card_fin,
      hA.2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

end ProbabilityTheory
