/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Binomial
import MathlibExt.Probability.Statistics.ExactTests.ClopperPearson

/-!
# The confidence-posterior median estimator of the nonlocal false discovery rate

Each of $N$ features has a test statistic, which lies in a rejection region $\mathcal T$ with
probability $\Pi_0$ when the feature's null hypothesis is true and $\Pi_1$ when it is false. With
prior null probability $\pi_0$, a statistic lies in $\mathcal T$ with probability
$\Pi = \pi_0 \Pi_0 + (1 - \pi_0) \Pi_1$, and the *nonlocal false discovery rate* of $\mathcal T$
is $\Phi = \pi_0 \Pi_0 / \Pi$. When the statistics are independent, the number $X$ of them in
$\mathcal T$ has the binomial law with parameters $N$ and $\Pi$. Bickel estimates $\Phi$ from
$X$ and $\Pi_0$ alone, conservatively, by replacing $\Pi$ with a binomial lower confidence bound
for it, and shows that the estimate is at least $\Phi$ with probability at least $1/2$, for
every $N$.

## Main definitions

* `binomialSignificance`: the significance function
  $S_C(\Pi; x) = \Pr(X > x) + C \Pr(X = x)$, for $X$ binomial with parameters $N$ and $\Pi$.
* `binomialSignificanceInv`: its inverse in $\Pi$,
  $S_C^{-1}(\alpha; x) = \inf\{\Pi \in [0,1] : \alpha \le S_C(\Pi; x)\}$.
* `confidencePosteriorMedian`: the estimate
  $\tilde\Phi_C(x) = \min(\Pi_0 / S_C^{-1}(1/2; x), 1)$.

## Main results

* `binomialSignificanceInv_binomialSignificance`: $S_C^{-1}(S_C(\Pi; x); x) = \Pi$ for
  $C < 1$ and $x < N$, and for $0 < C$ and $1 \le x \le N$, where $S_C(\cdot; x)$ is strictly
  increasing on $[0,1]$.
* `half_le_measureReal_nonlocalFdr_le_confidencePosteriorMedian`: median conservatism,
  $\Pr(\tilde\Phi_1(X) \ge \Phi) \ge 1/2$ for every $N$.

## Implementation notes

* $X$ has Mathlib's `ProbabilityTheory.binomial` law, the law of the number of elements of a
  random subset of an $N$-element set that contains each element independently with probability
  $\Pi$. The test statistics and the null indicators are not modelled: the theorems take the
  probabilities $\pi_0, \Pi_0, \Pi_1$ as numbers and $\Phi = \pi_0 \Pi_0 / \Pi$ as a quotient.
  `TwoGroupsModel.tailFdr` (`MathlibExt.Probability.Statistics.TwoGroupsTesting`) is that
  quotient for a two-groups model with densities.
* Lean's quotient by $0$ is $0$: $\Phi = 0$ when $\Pi = 0$. `confidencePosteriorMedian` reads
  a quotient by $S_C^{-1}(1/2; x) = 0$ as the cap $1$, the value of the source's
  $\Pi_0 / S_C^{-1}(1/2; x) \wedge 1$ when a positive quotient by $0$ is $+\infty$. The
  infimum of the empty set is $0$ in Lean's reals; $S_C^{-1}(\alpha; x)$ is $0$ when no
  $\Pi \in [0,1]$ has $\alpha \le S_C(\Pi; x)$.
* The source defines $S_C^{-1}$ by $S_C^{-1}(S_C(\Pi; x); x) = \Pi$. That identity fails where
  $S_C(\cdot; x)$ is constant: for $x > N$, where $S_C(\Pi; x) = 0$; for $x = N$ and $C = 0$,
  where $S_0(\Pi; N) = 0$; for $x = N = 0$, where $S_C(\Pi; 0) = C$; and for $C = 1$ and
  $x = 0$, where $S_1(\Pi; 0) = 1$.
* The proofs reuse the binomial upper tail `binomTail`
  (`MathlibExt.Probability.Distributions.BinomialTail`), its monotonicity in the success
  probability (`monotoneOn_binomTail`, `strictMonoOn_binomTail`), and its identification with
  Mathlib's `binomial` measure (`upperTail_binomial`, `binomial_real_Iic`). For $C = 1$,
  $S_1^{-1}(\alpha; x)$ is the Clopper–Pearson lower endpoint `clopperPearsonLower N x (2 * α)`
  (`MathlibExt.Probability.Statistics.ExactTests.ClopperPearson`).
* The median conservatism proof needs no monotonicity in $\Pi$: when $S_1(\Pi; x) \ge 1/2$ for
  the true $\Pi$, the infimum is at most $\Pi$, and the counts $x$ with $S_1(\Pi; x) \ge 1/2$
  form an initial segment $\{0, \dots, m\}$ with $\Pr(X \le m) > 1/2$.
* Not stated here: the source's statements about the plug-in estimate
  $\hat\Phi = (\Pi_0 / (X/N)) \wedge 1$, that it is the capped maximum-likelihood estimate of
  $\Pi_0 / \Pi$ and that it can fail median conservatism for $N = 1$ or $2$ (the tests exhibit
  a failure for $N = 1$); and its Lemma 2, on conservatism as $N \to \infty$ for independent
  and identically distributed statistics, which also concerns confidence-posterior means that
  are not defined here.

## References

* D. R. Bickel, "Simple estimators of false discovery rates given as few as one or two p-values
  without strong parametric assumptions", *Statistical Applications in Genetics and Molecular
  Biology* 12(4) (2013), <https://doi.org/10.1515/sagmb-2013-0003> (not read); read as
  arXiv:1106.4490v1 (2011), Section 2, equations (5)–(8), Proposition 1 and Lemma 2,
  <https://arxiv.org/abs/1106.4490v1>.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.AssociationTests.NonlocalFdrBinomialEstimator

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-- **Binomial significance function.** For a number $N$ of trials, a real $C$, a success
probability $\Pi \in [0,1]$ and a count $x$, the significance function is

$$S_C(\Pi; x) = \Pr(X > x) + C \Pr(X = x),$$

where $X$ has the binomial law with parameters $N$ and $\Pi$.

Source: introduced here, for the significance function $S_C$ of D. R. Bickel, *Statistical
Applications in Genetics and Molecular Biology* 12(4) (2013) (not read); read as
arXiv:1106.4490v1, Section 2, equation (5), which takes $C \in [0,1]$. -/
noncomputable def binomialSignificance (N : ℕ) (C : ℝ) (p : I) (x : ℕ) : ℝ :=
  (binomial N p).real (Set.Ioi x) + C * (binomial N p).real {x}

/-- **Inverse binomial significance function.** For a number $N$ of trials, a real $C$, a level
$\alpha$ and a count $x$,

$$S_C^{-1}(\alpha; x) = \inf\{\Pi \in [0,1] : \alpha \le S_C(\Pi; x)\},$$

where $S_C$ is the binomial significance function (`binomialSignificance`), and
$S_C^{-1}(\alpha; x) = 0$ when no $\Pi \in [0,1]$ has $\alpha \le S_C(\Pi; x)$.

Source: introduced here, for the inverse significance function $S_C^{-1}$ of D. R. Bickel,
*Statistical Applications in Genetics and Molecular Biology* 12(4) (2013) (not read); read as
arXiv:1106.4490v1, Section 2, equation (6), which defines it by
$S_C^{-1}(S_C(\Pi; x); x) = \Pi$. -/
noncomputable def binomialSignificanceInv (N : ℕ) (C α : ℝ) (x : ℕ) : ℝ :=
  sInf (Subtype.val '' {q : I | α ≤ binomialSignificance N C q x})

/-- **Confidence-posterior median estimate of the nonlocal false discovery rate.** For a number
$N$ of features, a real $C$, the probability $\Pi_0$ that a statistic lies in the rejection
region under its null hypothesis, and the number $x$ of statistics in the region, the estimate is

$$\tilde\Phi_C(x) = \min\bigl(\Pi_0 / S_C^{-1}(1/2; x),\ 1\bigr),$$

read as $1$ when $S_C^{-1}(1/2; x) = 0$, where $S_C^{-1}$ is the inverse binomial significance
function (`binomialSignificanceInv`).

Source: introduced here, for the confidence-posterior median $\tilde\Phi_C$ of D. R. Bickel,
*Statistical Applications in Genetics and Molecular Biology* 12(4) (2013) (not read); read as
arXiv:1106.4490v1, Section 2, equation (8), which writes $\tilde\Phi$ for $\tilde\Phi_1$. -/
noncomputable def confidencePosteriorMedian (N : ℕ) (C P₀ : ℝ) (x : ℕ) : ℝ :=
  if binomialSignificanceInv N C (1 / 2) x = 0 then 1
  else min (P₀ / binomialSignificanceInv N C (1 / 2) x) 1

/-! ### Reduction to the binomial upper tail -/

open MathlibExt.Probability.Statistics.ExactTests

private theorem binomial_real_Ici (N : ℕ) (p : I) (x : ℕ) :
    (binomial N p).real (Set.Ici x) = binomTail N x p := by
  rw [← upperTail_binomial]
  rfl

private theorem binomial_real_Ioi (N : ℕ) (p : I) (x : ℕ) :
    (binomial N p).real (Set.Ioi x) = binomTail N (x + 1) p := by
  rw [← upperTail_binomial]
  rfl

private theorem binomialSignificance_eq (N : ℕ) (C : ℝ) (p : I) (x : ℕ) :
    binomialSignificance N C p x = (1 - C) * binomTail N (x + 1) p + C * binomTail N x p := by
  have h : (binomial N p).real {x} = binomTail N x p - binomTail N (x + 1) p := by
    rw [← binomial_real_Ici, ← binomial_real_Ioi, ← Set.insert_Ioi, Set.insert_eq,
      measureReal_union (Set.disjoint_singleton_left.2 (lt_irrefl x)) MeasurableSet.of_discrete]
    ring
  rw [binomialSignificance, binomial_real_Ioi, h]
  ring

private theorem strictMono_binomialSignificance {N : ℕ} {C : ℝ} (hC : C ∈ Set.Icc (0 : ℝ) 1)
    {x : ℕ} (hx : (C < 1 ∧ x < N) ∨ (0 < C ∧ 0 < x ∧ x ≤ N)) :
    StrictMono fun q : I => binomialSignificance N C q x := by
  intro q q' hqq'
  have hlt : (q : ℝ) < q' := hqq'
  simp only [binomialSignificance_eq]
  rcases hx with ⟨hC1, hxN⟩ | ⟨hC0, hx0, hxN⟩
  · have h1 := strictMonoOn_binomTail (Nat.succ_pos x) hxN q.2 q'.2 hlt
    have h2 := monotoneOn_binomTail N x q.2 q'.2 hlt.le
    have := mul_lt_mul_of_pos_left h1 (sub_pos.2 hC1)
    have := mul_le_mul_of_nonneg_left h2 hC.1
    linarith
  · have h1 := monotoneOn_binomTail N (x + 1) q.2 q'.2 hlt.le
    have h2 := strictMonoOn_binomTail hx0 hxN q.2 q'.2 hlt
    have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hC.2)
    have := mul_lt_mul_of_pos_left h2 hC0
    linarith

private theorem binomialSignificanceInv_one (N : ℕ) (α : ℝ) (x : ℕ) :
    binomialSignificanceInv N 1 α x = clopperPearsonLower N x (2 * α) := by
  rw [binomialSignificanceInv, clopperPearsonLower, mul_div_cancel_left₀ α two_ne_zero]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq, binomialSignificance_eq, sub_self, zero_mul,
    zero_add, one_mul]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.2, hq⟩
  · rintro ⟨hr, h⟩
    exact ⟨⟨r, hr⟩, h, rfl⟩

/-- **The inverse binomial significance function inverts the significance function.** Let $N$ be
a number of trials and $C \in [0,1]$, and let $x$ be a count with $C < 1$ and $x < N$, or with
$0 < C$ and $1 \le x \le N$. Then for every success probability $\Pi \in [0,1]$,

$$S_C^{-1}\bigl(S_C(\Pi; x); x\bigr) = \Pi,$$

where $S_C$ is the binomial significance function (`binomialSignificance`) and $S_C^{-1}$ its
inverse (`binomialSignificanceInv`).

Source: derived here, for equation (6) of D. R. Bickel, *Statistical Applications in Genetics
and Molecular Biology* 12(4) (2013) (not read); read as arXiv:1106.4490v1, Section 2, where this
identity defines $S_C^{-1}$. -/
theorem binomialSignificanceInv_binomialSignificance {N : ℕ} {C : ℝ}
    (hC : C ∈ Set.Icc (0 : ℝ) 1) {x : ℕ} (hx : (C < 1 ∧ x < N) ∨ (0 < C ∧ 0 < x ∧ x ≤ N))
    (p : I) : binomialSignificanceInv N C (binomialSignificance N C p x) x = p := by
  have hmono := strictMono_binomialSignificance hC hx
  refine IsLeast.csInf_eq ⟨⟨p, Set.mem_ofPred.2 le_rfl, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact hmono.le_iff_le.1 hq

/-! ### Median conservatism -/

-- The counts `x` with `Pr(X ≥ x) ≥ 1/2` form an initial segment `{0, …, m}` of probability
-- `Pr(X ≤ m) > 1/2`.
private theorem half_le_measureReal_setOf_half_le_binomTail (N : ℕ) (p : I) :
    1 / 2 ≤ (binomial N p).real {x | 1 / 2 ≤ binomTail N x p} := by
  classical
  have hex : ∃ x, binomTail N x p < 1 / 2 :=
    ⟨N + 1, by rw [binomTail_of_lt (Nat.lt_succ_self N)]; norm_num⟩
  have hk : binomTail N (Nat.find hex) p < 1 / 2 := Nat.find_spec hex
  have hk0 : Nat.find hex ≠ 0 := fun h => by
    rw [h, binomTail_zero] at hk
    norm_num at hk
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hanti : Antitone fun k => binomTail N k p :=
    antitone_nat_of_succ_le fun k => binomTail_succ_le N k p.2.1 p.2.2
  have hset : {x | 1 / 2 ≤ binomTail N x p} = Set.Iic m := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    constructor
    · intro h
      by_contra hmx
      have := hanti (show Nat.find hex ≤ x by omega)
      linarith
    · exact fun hx => not_lt.1 (Nat.find_min hex (by omega))
  rw [hset, binomial_real_Iic, ← Nat.succ_eq_add_one, ← hm]
  linarith

/-- **The confidence-posterior median estimator of the nonlocal false discovery rate is median
conservative.** Let $N$ be a number of features, $\pi_0 \in [0,1]$ the probability that a
feature's null hypothesis is true, and $\Pi_0, \Pi_1 \in [0,1]$ the probabilities that its test
statistic lies in a rejection region when its null hypothesis is true and when it is false. Let
$\Pi = \pi_0 \Pi_0 + (1 - \pi_0) \Pi_1$, and let $\Phi = \pi_0 \Pi_0 / \Pi$ be the nonlocal false
discovery rate, with $\Phi = 0$ when $\Pi = 0$. If the number $X$ of statistics in the region has
the binomial law with parameters $N$ and $\Pi$, then

$$\Pr\bigl(\tilde\Phi_1(X) \ge \Phi\bigr) \ge \tfrac12,$$

where $\tilde\Phi_1$ is the confidence-posterior median estimate with $C = 1$
(`confidencePosteriorMedian`). This holds for every $N$, $N = 0$ included.

Source: derived here, for Proposition 1 of D. R. Bickel, *Statistical Applications in Genetics
and Molecular Biology* 12(4) (2013) (not read); read as arXiv:1106.4490v1, Section 2. -/
theorem half_le_measureReal_nonlocalFdr_le_confidencePosteriorMedian {N : ℕ} {π₀ P₀ P₁ : ℝ}
    (hπ₀ : π₀ ∈ Set.Icc (0 : ℝ) 1) (hP₀ : P₀ ∈ Set.Icc (0 : ℝ) 1)
    (hP₁ : P₁ ∈ Set.Icc (0 : ℝ) 1) {p : I} (hp : (p : ℝ) = π₀ * P₀ + (1 - π₀) * P₁) :
    1 / 2 ≤ (binomial N p).real {x | π₀ * P₀ / p ≤ confidencePosteriorMedian N 1 P₀ x} := by
  refine (half_le_measureReal_setOf_half_le_binomTail N p).trans
    (measureReal_mono fun x hx => ?_)
  simp only [Set.mem_ofPred_eq] at hx ⊢
  have hs_le : binomialSignificanceInv N 1 (1 / 2) x ≤ p := by
    rw [binomialSignificanceInv_one]
    exact clopperPearsonLower_le_of_le_binomTail p.2
      (by rwa [mul_div_cancel_left₀ _ two_ne_zero])
  have hs_nonneg : 0 ≤ binomialSignificanceInv N 1 (1 / 2) x := by
    rw [binomialSignificanceInv_one]
    exact (clopperPearsonLower_mem_Icc N x _).1
  have hΦ_le_one : π₀ * P₀ / p ≤ 1 := by
    rcases eq_or_lt_of_le p.2.1 with hp0 | hp0
    · rw [← hp0, div_zero]
      exact zero_le_one
    · rw [div_le_one hp0, hp]
      nlinarith [hπ₀.2, hP₁.1]
  rw [confidencePosteriorMedian]
  split_ifs with h0
  · exact hΦ_le_one
  · refine le_min ?_ hΦ_le_one
    have hspos : 0 < binomialSignificanceInv N 1 (1 / 2) x := lt_of_le_of_ne hs_nonneg (Ne.symm h0)
    have hp0 : 0 < (p : ℝ) := hspos.trans_le hs_le
    calc π₀ * P₀ / p ≤ P₀ / p :=
          div_le_div_of_nonneg_right (mul_le_of_le_one_left hP₀.1 hπ₀.2) hp0.le
      _ ≤ P₀ / binomialSignificanceInv N 1 (1 / 2) x :=
          div_le_div_of_nonneg_left hP₀.1 hspos hs_le

end Domains.Biology.StatisticalGenetics.AssociationTests.NonlocalFdrBinomialEstimator
