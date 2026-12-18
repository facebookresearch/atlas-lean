/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.UCB.RegretBound

/-!
# Tail bounds for the horizon index of UCB$^\ast$

This module defines the horizon bonus $\sqrt{2 \log (T / s) / s}$ (`horizonBonus`) of the index
of the strategy UCB$^\ast$ for a horizon $T$, and bounds, at a fixed count $s$, the deviations of
the empirical mean of the first $s$ entries of an arm's reward stack under the law of the stacks
(`UCB.stackLaw`) of a stochastic bandit whose centred rewards are $1$-subgaussian.

## Main definitions and results

* `horizonBonus T s`: the horizon bonus.
* `measureReal_empMean_ge`: the empirical mean exceeds the arm's mean by $\varepsilon$.
* `measureReal_empMean_add_bonus_le`: the empirical mean plus the horizon bonus falls below the
  arm's mean minus $\varepsilon$.
* `sum_exp_tails_bounded`: the sums over the counts $s = 1, \dots, T$ of the two tail terms are
  bounded uniformly in $T$.
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory

namespace Cslib.MachineLearning.Bandit.GaussianCommitComparison

/-! ### The horizon bonus -/

/-- **Exploration bonus of UCB$^\ast$.** For a horizon $T \in \mathbb{N}$ and a count
$s \in \mathbb{N}$, the horizon bonus is the real number

$$\sqrt{\frac{2 \log (T / s)}{s}},$$

where $\log$ is the natural logarithm. It is the exploration term of the index
$\hat\mu_i(t - 1) + \sqrt{\frac{2}{N_i(t - 1)} \log \frac{T}{N_i(t - 1)}}$ of the strategy
UCB$^\ast$ for the horizon $T$, at the number $s = N_i(t - 1)$ of plays of arm $i$ in the first
$t - 1$ rounds, $\hat\mu_i(t - 1)$ being the mean of their rewards.

The source does not state a value for $s = 0$. In Lean, $T$ and $s$ are cast to the reals, and
Lean's conventions $x / 0 = 0$, $\log 0 = 0$ and $\sqrt{x} = 0$ for $x < 0$ make the horizon
bonus $0$ for $s = 0$ and for $s > T$.

Source: A. Garivier, T. Lattimore and E. Kaufmann, *On Explore-Then-Commit Strategies*,
Advances in Neural Information Processing Systems 29 (NeurIPS 2016), §4 (begins on p. 6),
Algorithm 5, line 3 (p. 7).
<https://proceedings.neurips.cc/paper_files/paper/2016/file/ef575e8837d065a1683c022d2077d342-Paper.pdf>
-/
noncomputable def horizonBonus (T s : ℕ) : ℝ := Real.sqrt (2 * Real.log ((T : ℝ) / s) / s)

/-- **Nonnegative horizon bonus.** For natural horizon $T$ and sample count $s$, the exploration
bonus $\sqrt{2\log(T/s)/s}$ is nonnegative, including zero-count inputs.

Source: A. Garivier, T. Lattimore and E. Kaufmann, *On Explore-Then-Commit Strategies*,
Advances in Neural Information Processing Systems 29 (NeurIPS 2016), §4 (begins on p. 6),
Algorithm 5, line 3 (p. 7).
This statement uses the total real square-root convention.
<https://proceedings.neurips.cc/paper_files/paper/2016/file/ef575e8837d065a1683c022d2077d342-Paper.pdf>
-/
theorem horizonBonus_nonneg (T s : ℕ) : 0 ≤ horizonBonus T s := Real.sqrt_nonneg _

/-- **Confidence parameter of the horizon bonus.** At horizon $T$ and sample count $s$, the
horizon bonus equals the UCB($\delta$) bonus $\sqrt{2\log(1/\delta)/s}$ at $\delta=s/T$.
Both expressions use total real division at zero.

Source: A. Garivier, T. Lattimore and E. Kaufmann, *On Explore-Then-Commit Strategies*,
Advances in Neural Information Processing Systems 29 (NeurIPS 2016), §4 (begins on p. 6),
Algorithm 5, line 3 (p. 7).
The source does not state the change of parameter.
<https://proceedings.neurips.cc/paper_files/paper/2016/file/ef575e8837d065a1683c022d2077d342-Paper.pdf>
-/
theorem horizonBonus_eq_bonus (T s : ℕ) : horizonBonus T s = UCB.bonus ((s : ℝ) / T) s := by
  rw [horizonBonus, UCB.bonus, one_div_div]

/-- **Squared horizon bonus.** For the UCB$^\ast$ exploration bonus at horizon $T$ and arm-pull
count $1\le s\le T$, multiplying the squared bonus by $s$ gives $2\log(T/s)$.

Source: A. Garivier, T. Lattimore and E. Kaufmann, *On Explore-Then-Commit Strategies*,
Advances in Neural Information Processing Systems 29 (NeurIPS 2016), §4 (begins on p. 6),
Algorithm 5, line 3 (p. 7).
The algorithm specifies the exploration bonus; the paper does not state this algebraic identity.
<https://proceedings.neurips.cc/paper_files/paper/2016/file/ef575e8837d065a1683c022d2077d342-Paper.pdf>
-/
theorem mul_horizonBonus_sq {T s : ℕ} (hs : 0 < s) (hsT : s ≤ T) :
    (s : ℝ) * horizonBonus T s ^ 2 = 2 * Real.log ((T : ℝ) / s) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hlog : 0 ≤ Real.log ((T : ℝ) / s) :=
    Real.log_nonneg ((one_le_div hsR).2 (by exact_mod_cast hsT))
  rw [horizonBonus, Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hlog) hsR.le),
    mul_div_assoc', mul_div_cancel_left₀ _ hsR.ne']

/-! ### Fixed-count deviations -/

variable {k : ℕ} {ν : StochasticBandit k}

/-- **Upper tail of a fixed stack average.** Let each arm have $1$-sub-Gaussian centered rewards.
For $s\ge1$ entries of arm $j$ of mean $\mu_j$, their average $\hat\mu_{j,s}$ is at least
$\mu_j+\varepsilon$ with probability at most $\exp(-s\varepsilon^2/2)$ for every $\varepsilon>0$.
Probability is under the independent reward-stack law.

Source: A. Garivier, T. Lattimore and E. Kaufmann, *On Explore-Then-Commit Strategies*,
Advances in Neural Information Processing Systems 29 (NeurIPS 2016), §4 (begins on p. 6;
states the UCB$^\ast$ index in Algorithm 5 and gives Theorem 8, both on p. 7); the source
does not state this inequality.
<https://proceedings.neurips.cc/paper_files/paper/2016/file/ef575e8837d065a1683c022d2077d342-Paper.pdf>
-/
theorem measureReal_empMean_ge
    (hν : ∀ j, HasSubgaussianMGF (fun r ↦ r - ν.mean j) 1 (ν.law j)) (j : Fin k) {ε : ℝ}
    (hε : 0 < ε) {s : ℕ} (hs : 0 < s) :
    (UCB.stackLaw ν).real {X | ν.mean j + ε ≤ UCB.empMean (fun r ↦ X r j) s} ≤
      Real.exp (-(s : ℝ) * ε ^ 2 / 2) := by
  have hs1 : 1 ≤ s := hs
  have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
    (UCB.iIndepFun_entry_sub ν j (ν.mean j)) (n := s)
    (fun m _ ↦ UCB.hasSubgaussianMGF_entry_sub hν m j) (ε := s * ε)
    (mul_nonneg (Nat.cast_nonneg s) hε.le)
  rw [← UCB.setOf_le_empMean_eq j _ _ hs1, UCB.tail_exponent_eq hs1] at h
  refine h.trans_eq ?_
  rw [neg_mul]

/-- **Lower tail of a fixed horizon index.** For $1\le s\le T$, let $B=\sqrt{2\log(T/s)/s}$ and
let $M$ be the average of the first $s$ independent stack observations of an arm with mean $\mu$.
If the centered arm rewards are $1$-sub-Gaussian, then under the independent stack law
$T\Pr(M+B\le\mu-\varepsilon)\le s\exp(-s\varepsilon^2/2)$ for every $\varepsilon>0$.

Source: A. Garivier, T. Lattimore and E. Kaufmann, *On Explore-Then-Commit Strategies*,
Advances in Neural Information Processing Systems 29 (NeurIPS 2016), §4 (begins on p. 6;
states the UCB$^\ast$ index in Algorithm 5 and gives Theorem 8, both on p. 7); the source
does not state this inequality.
<https://proceedings.neurips.cc/paper_files/paper/2016/file/ef575e8837d065a1683c022d2077d342-Paper.pdf>
-/
theorem measureReal_empMean_add_bonus_le
    (hν : ∀ j, HasSubgaussianMGF (fun r ↦ r - ν.mean j) 1 (ν.law j)) (j : Fin k) {ε : ℝ}
    (hε : 0 < ε) {T s : ℕ} (hs : 0 < s) (hsT : s ≤ T) :
    (T : ℝ) * (UCB.stackLaw ν).real
        {X | UCB.empMean (fun r ↦ X r j) s + horizonBonus T s ≤ ν.mean j - ε} ≤
      (s : ℝ) * Real.exp (-(s : ℝ) * ε ^ 2 / 2) := by
  have hs1 : 1 ≤ s := hs
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hTR : (0 : ℝ) < T := by exact_mod_cast hs.trans_le hsT
  have hb0 := horizonBonus_nonneg T s
  have hsb := mul_horizonBonus_sq hs hsT
  have hset : {X : ℕ → Fin k → ℝ | UCB.empMean (fun r ↦ X r j) s + horizonBonus T s ≤
      ν.mean j - ε} =
      {X | UCB.empMean (fun r ↦ X r j) s ≤ ν.mean j - (horizonBonus T s + ε)} := by
    ext X
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
    (UCB.iIndepFun_sub_entry ν j (ν.mean j)) (n := s)
    (fun m _ ↦ UCB.hasSubgaussianMGF_sub_entry hν m j) (ε := s * (horizonBonus T s + ε))
    (mul_nonneg hsR.le (add_nonneg hb0 hε.le))
  rw [← UCB.setOf_empMean_le_eq j _ _ hs1, UCB.tail_exponent_eq hs1] at h
  rw [hset]
  calc (T : ℝ) * (UCB.stackLaw ν).real
        {X | UCB.empMean (fun r ↦ X r j) s ≤ ν.mean j - (horizonBonus T s + ε)}
      ≤ T * Real.exp (-(s * (horizonBonus T s + ε) ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left h hTR.le
    _ ≤ T * (Real.exp (-Real.log ((T : ℝ) / s)) * Real.exp (-(s : ℝ) * ε ^ 2 / 2)) := by
        rw [← Real.exp_add]
        gcongr
        nlinarith [mul_nonneg (mul_nonneg hsR.le hb0) hε.le]
    _ = s * Real.exp (-(s : ℝ) * ε ^ 2 / 2) := by
        rw [Real.exp_neg, Real.exp_log (div_pos hTR hsR), inv_div, ← mul_assoc,
          mul_div_cancel₀ _ hTR.ne']

/-! ### Summing the tails over the counts -/

/-- **Uniform sum of the empirical tail terms.** For each $\varepsilon>0$ there is a finite real
$C$ such that $\sum_{s=1}^T(1+s)\exp(-s\varepsilon^2/2)\le C$ for every natural $T$.

Source: A. Garivier, T. Lattimore and E. Kaufmann, *On Explore-Then-Commit Strategies*,
Advances in Neural Information Processing Systems 29 (NeurIPS 2016), §4 (begins on p. 6;
states the UCB$^\ast$ index in Algorithm 5 and gives Theorem 8, both on p. 7); the source
does not state this inequality.
<https://proceedings.neurips.cc/paper_files/paper/2016/file/ef575e8837d065a1683c022d2077d342-Paper.pdf>
-/
theorem sum_exp_tails_bounded {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ T : ℕ, ∑ s ∈ Icc 1 T,
      (Real.exp (-(s : ℝ) * ε ^ 2 / 2) + (s : ℝ) * Real.exp (-(s : ℝ) * ε ^ 2 / 2)) ≤ C := by
  have hq0 : 0 ≤ Real.exp (-ε ^ 2 / 2) := (Real.exp_pos _).le
  have hq1 : Real.exp (-ε ^ 2 / 2) < 1 := by
    rw [Real.exp_lt_one_iff]
    have := pow_pos hε 2
    linarith
  have hpow : ∀ s : ℕ, Real.exp (-(s : ℝ) * ε ^ 2 / 2) = Real.exp (-ε ^ 2 / 2) ^ s := fun s ↦ by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hsum : Summable fun s : ℕ ↦
      Real.exp (-ε ^ 2 / 2) ^ s + (s : ℝ) * Real.exp (-ε ^ 2 / 2) ^ s := by
    refine (summable_geometric_of_lt_one hq0 hq1).add ?_
    have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (r := Real.exp (-ε ^ 2 / 2)) (by rwa [Real.norm_of_nonneg hq0])
    simpa only [pow_one] using h
  refine ⟨∑' s : ℕ, (Real.exp (-ε ^ 2 / 2) ^ s + (s : ℝ) * Real.exp (-ε ^ 2 / 2) ^ s),
    fun T ↦ ?_⟩
  simp_rw [hpow]
  exact hsum.sum_le_tsum _ fun s _ ↦ by positivity

end Cslib.MachineLearning.Bandit.GaussianCommitComparison
