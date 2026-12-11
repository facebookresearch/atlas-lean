/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Order.Basic
public import MathlibExt.Probability.Distributions.Hypergeometric
public import MathlibExt.Probability.OddsRatio
import MathlibExt.Data.Finset.PowersetCardOverlap
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Log-odds affinity under the extended hypergeometric model

Two species on $N$ sites (Mainali and Slud): species $A$ occupies a uniformly random set of $m_A$
sites, and species $B$ then occupies each site independently, with probability $p_1$ where $A$ is
present and $p_2$ where it is not (`urnProb`). Given that $B$ occupies $m_B$ sites, the number $X$
of sites that both species occupy follows the extended hypergeometric distribution (`extHypergeom`)
with the log odds ratio $\alpha = \log\frac{p_1(1-p_2)}{p_2(1-p_1)}$, the affinity of the two
species. The distribution is an exponential tilt of the hypergeometric one, of
`MathlibExt.Probability.Distributions.Hypergeometric`, by $e^{k\alpha}$, which makes its
distribution function strictly decreasing in $\alpha$ and its likelihood ratios monotone in $x$; the
median interval and the test-inverted confidence intervals of the source rest on these.

## Main results

- `urn_conditional_law`: the urn's masses sum to $1$, and the conditional law of $X$ given
  $|B| = m_B$ is the extended hypergeometric distribution with parameter $\alpha$, the same for
  every $p_1, p_2$ with the same $\alpha$ and with the roles of $A$ and $B$ swapped.
- `extHypergeom_zero`: for $\alpha = 0$ it is the hypergeometric distribution.
- `logLinear_odds_ratio`: the log odds ratio of a positive $2 \times 2$ table in terms of a
  log-linear decomposition, under the sum-to-zero and the indicator constraints, and the urn's
  table.
- `cdf_strictAnti_tendsto`: the distribution function $F(x, \alpha)$ decreases strictly in $\alpha$,
  from $1$ to $0$, for $L \le x < U$.
- `median_set_eq_Icc`: for $L < x < U$, the $\alpha$ for which $x$ is a median form the closed
  interval $[F(x-1,\cdot)^{-1}(1/2), F(x,\cdot)^{-1}(1/2)]$, whose interior is the median interval.
- `likelihood_extremes`: the likelihood at $X = L$ decreases strictly in $\alpha$ and tends to $1$
  as $\alpha \to -\infty$, and at $X = U$ it increases strictly and tends to $1$ as
  $\alpha \to \infty$.
- `testInverted_interval`: the monotone likelihood ratio, the two tails of the equal-tailed test,
  and the test-inverted confidence set, an interval whose coverage probability is at least
  $1 - \gamma$.

## Notes

For $m_A \le N$ and $0 \le p_1, p_2 \le 1$ the masses of `urnProb` are nonnegative and sum to $1$,
so they make the pairs $(A, B)$ of sets of sites a finite probability space; the conditional
probabilities are ratios of its probabilities. Not stated here: the approximate normality of the
maximum likelihood estimator for large counts, the capped values $\mp\log(2N^2)$ that the source's
software reports at the extreme counts, and the existence of a maximiser of the likelihood for
$L < X < U$.

## References

- K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric of
  affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS
  ONE 20(1) (2025), e0316650, https://doi.org/10.1371/journal.pone.0316650, section "Models,
  parameters and intervals": "The parameter" ((1) and (2)), "The maximum likelihood estimator",
  "Special handling of the most extreme co-occurrences", "Advances: The median interval" ((3)) and
  "Advances: Four types of confidence intervals" ((4)).
- A. Agresti, *Categorical Data Analysis*, 2nd ed., Wiley (2002), Section 8.1 (not read).
-/

@[expose] public section

namespace Domains.Biology.Ecology.CooccurrenceAffinity

open Finset Real Filter Topology
open ProbabilityTheory (oddsRatio)

/-- **The extended hypergeometric distribution.** For natural numbers $N$, $m_A$, $m_B$, a real
$\alpha$ and a natural number $k$, with $L = \max(m_A + m_B - N, 0)$ and $U = \min(m_A, m_B)$, the
value at $k$ is

$$\frac{\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{k\alpha}}
{\sum_{j=L}^{U}\binom{m_A}{j}\binom{N-m_A}{m_B-j}e^{j\alpha}}$$

for $L \le k \le U$, and $0$ for every other $k$. The subtractions are those of the natural numbers,
which cut off at $0$. For $m_A, m_B \le N$ every term of the sum is positive, and these values are
the probabilities of the extended hypergeometric distribution on $\{L, \dots, U\}$; otherwise no $k$
satisfies $L \le k \le U$, and every value is $0$.

Source: introduced here, for the distribution (2) of K. P. Mainali and E. Slud,
"CooccurrenceAffinity: An R package for computing a novel metric of affinity in co-occurrence data
that corrects for pervasive errors in traditional indices", PLOS ONE 20(1) (2025), e0316650, section
"The parameter", which is defined there for the number of sites that two species both occupy, out of
$N$ sites, the first species occupying $m_A$ of them and the second $m_B$. -/
noncomputable def extHypergeom (N mA mB : ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  if k ∈ Icc (mA + mB - N) (min mA mB) then
    (mA.choose k * (N - mA).choose (mB - k) : ℝ) * exp (k * α) /
      ∑ j ∈ Icc (mA + mB - N) (min mA mB),
        (mA.choose j * (N - mA).choose (mB - j) : ℝ) * exp (j * α)
  else 0

section Basic

variable {N mA mB : ℕ}

-- The weight of `k` in the support.
private theorem weight_pos (hA : mA ≤ N) {k : ℕ}
    (hk : k ∈ Icc (mA + mB - N) (min mA mB)) :
    (0 : ℝ) < mA.choose k * (N - mA).choose (mB - k) := by
  rw [mem_Icc] at hk
  have h1 : k ≤ mA := le_trans hk.2 (min_le_left _ _)
  have h2 : mB - k ≤ N - mA := by omega
  have := Nat.choose_pos h1
  have := Nat.choose_pos h2
  positivity

private theorem support_nonempty (hA : mA ≤ N) (hB : mB ≤ N) :
    (Icc (mA + mB - N) (min mA mB)).Nonempty :=
  ⟨min mA mB, mem_Icc.2 ⟨by omega, le_rfl⟩⟩

private theorem denom_pos (hA : mA ≤ N) (hB : mB ≤ N) (α : ℝ) :
    0 < ∑ j ∈ Icc (mA + mB - N) (min mA mB),
      (mA.choose j * (N - mA).choose (mB - j) : ℝ) * exp (j * α) :=
  sum_pos (fun _ hj => mul_pos (weight_pos hA hj) (exp_pos _)) (support_nonempty hA hB)

private theorem extHypergeom_nonneg (N mA mB : ℕ) (α : ℝ) (k : ℕ) :
    0 ≤ extHypergeom N mA mB α k := by
  unfold extHypergeom
  split_ifs
  · apply div_nonneg (by positivity)
    exact sum_nonneg fun _ _ => by positivity
  · exact le_rfl

private theorem sum_extHypergeom (hA : mA ≤ N) (hB : mB ≤ N) (α : ℝ) :
    ∑ k ∈ Icc (mA + mB - N) (min mA mB), extHypergeom N mA mB α k = 1 := by
  have hpos := denom_pos hA hB α
  rw [Finset.sum_congr rfl fun k hk => by rw [extHypergeom, ite_eq_left hk], ← Finset.sum_div,
    div_self hpos.ne']

-- The weight vanishes off the support.
private theorem weight_eq_zero (hA : mA ≤ N) {k : ℕ} (hk : k ≤ mB)
    (hk' : k ∉ Icc (mA + mB - N) (min mA mB)) :
    (mA.choose k * (N - mA).choose (mB - k) : ℝ) = 0 := by
  rw [mem_Icc, not_and_or] at hk'
  rcases hk' with h | h
  · have : N - mA < mB - k := by omega
    simp [Nat.choose_eq_zero_of_lt this]
  · have : mA < k := by omega
    simp [Nat.choose_eq_zero_of_lt this]

-- Vandermonde's identity over the support.
private theorem sum_weight_support (hA : mA ≤ N) (hB : mB ≤ N) :
    ∑ j ∈ Icc (mA + mB - N) (min mA mB), (mA.choose j * (N - mA).choose (mB - j) : ℝ) =
      N.choose mB := by
  have h1 := ProbabilityTheory.sum_hypergeometricReal hA hB
  have hpos : (0 : ℝ) < N.choose mB := by exact_mod_cast Nat.choose_pos hB
  have h2 : ∑ j ∈ range (mB + 1), (mA.choose j * (N - mA).choose (mB - j) : ℝ) =
      N.choose mB := by
    rw [← div_eq_one_iff_eq hpos.ne', Finset.sum_div, ← h1]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ProbabilityTheory.hypergeometricReal_of_le (Nat.lt_succ_iff.1 (mem_range.1 hj))]
  rw [← h2]
  refine Finset.sum_subset (fun j hj => ?_) (fun j hj hj' => ?_)
  · rw [mem_Icc] at hj
    exact mem_range.2 (by omega)
  · rw [mem_range] at hj
    rw [mem_Icc, not_and_or] at hj'
    rcases hj' with h | h
    · have : N - mA < mB - j := by omega
      simp [Nat.choose_eq_zero_of_lt this]
    · have : mA < j := by omega
      simp [Nat.choose_eq_zero_of_lt this]

/-- **Zero affinity gives the hypergeometric distribution.** Let $m_A, m_B \le N$, with
$L = \max(m_A + m_B - N, 0)$ and $U = \min(m_A, m_B)$, and for a real $a$ and a natural number $k$
let $P_a(X = k)$ be the extended hypergeometric probability
$\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{ka} / \sum_{j=L}^{U}\binom{m_A}{j}\binom{N-m_A}{m_B-j}e^{ja}$
of $k$ for $L \le k \le U$, and $0$ for other $k$. For every natural number $k$, $P_0(X = k)$ is the
hypergeometric probability $\binom{m_A}{k}\binom{N-m_A}{m_B-k}/\binom{N}{m_B}$ when $k \le m_B$, and
$0$ when $k > m_B$.

Source: K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric
of affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS
ONE 20(1) (2025), e0316650, section "The parameter" and Fig 2, which states that for zero affinity
the distribution of the number of sites that both species occupy is the hypergeometric null
distribution; the proof is derived here. -/
theorem extHypergeom_zero (hA : mA ≤ N) (hB : mB ≤ N) (k : ℕ) :
    extHypergeom N mA mB 0 k = ProbabilityTheory.hypergeometricReal N mA mB k := by
  unfold extHypergeom
  simp only [mul_zero, exp_zero, mul_one]
  rw [sum_weight_support hA hB]
  split_ifs with hk
  · rw [ProbabilityTheory.hypergeometricReal_of_le (by rw [mem_Icc] at hk; omega)]
  · rw [mem_Icc, not_and_or] at hk
    rcases hk with h | h
    · by_cases hkB : k ≤ mB
      · rw [ProbabilityTheory.hypergeometricReal_of_le hkB]
        have : N - mA < mB - k := by omega
        simp [Nat.choose_eq_zero_of_lt this]
      · rw [ProbabilityTheory.hypergeometricReal_of_lt (by omega)]
    · by_cases hkB : k ≤ mB
      · have : mA < k := by omega
        rw [ProbabilityTheory.hypergeometricReal_of_lt' this]
      · rw [ProbabilityTheory.hypergeometricReal_of_lt (by omega)]

-- `C(M, a) C(M - a, b) = C(M, b) C(M - b, a)`.
private theorem choose_mul_choose_comm (M a b : ℕ) :
    M.choose a * (M - a).choose b = M.choose b * (M - b).choose a := by
  have h1 := Nat.choose_mul (n := M) (k := a + b) (s := a) (by omega)
  have h2 := Nat.choose_mul (n := M) (k := a + b) (s := b) (by omega)
  rw [Nat.add_sub_cancel_left] at h1
  rw [Nat.add_sub_cancel] at h2
  rw [← h1, ← h2, Nat.choose_symm_add]

-- The symmetry of the weights, up to a factor that does not depend on `k`.
private theorem weight_comm (hA : mA ≤ N) (hB : mB ≤ N) {k : ℕ}
    (hk : k ∈ Icc (mA + mB - N) (min mA mB)) :
    mA.choose k * (N - mA).choose (mB - k) * N.choose mA =
      mB.choose k * (N - mB).choose (mA - k) * N.choose mB := by
  rw [mem_Icc] at hk
  have hkA : k ≤ mA := le_trans hk.2 (min_le_left _ _)
  have hkB : k ≤ mB := le_trans hk.2 (min_le_right _ _)
  have e1 := Nat.choose_mul (n := N) (k := mA) (s := k) hkA
  have e2 := Nat.choose_mul (n := N) (k := mB) (s := k) hkB
  have e3 := choose_mul_choose_comm (N - k) (mA - k) (mB - k)
  have e4 : N - k - (mA - k) = N - mA := by omega
  have e5 : N - k - (mB - k) = N - mB := by omega
  rw [e4, e5] at e3
  calc mA.choose k * (N - mA).choose (mB - k) * N.choose mA
      = (N.choose mA * mA.choose k) * (N - mA).choose (mB - k) := by ring
    _ = N.choose k * ((N - k).choose (mA - k) * (N - mA).choose (mB - k)) := by rw [e1]; ring
    _ = N.choose k * ((N - k).choose (mB - k) * (N - mB).choose (mA - k)) := by rw [e3]
    _ = (N.choose mB * mB.choose k) * (N - mB).choose (mA - k) := by rw [e2]; ring
    _ = mB.choose k * (N - mB).choose (mA - k) * N.choose mB := by ring

private theorem extHypergeom_comm (hA : mA ≤ N) (hB : mB ≤ N) (α : ℝ) (k : ℕ) :
    extHypergeom N mA mB α k = extHypergeom N mB mA α k := by
  have hS : Icc (mA + mB - N) (min mA mB) = Icc (mB + mA - N) (min mB mA) := by
    rw [add_comm, min_comm]
  have hcA : (0 : ℝ) < N.choose mA := by exact_mod_cast Nat.choose_pos hA
  have hcB : (0 : ℝ) < N.choose mB := by exact_mod_cast Nat.choose_pos hB
  have hw : ∀ j ∈ Icc (mA + mB - N) (min mA mB),
      (mA.choose j * (N - mA).choose (mB - j) : ℝ) =
        (mB.choose j * (N - mB).choose (mA - j) : ℝ) * (N.choose mB / N.choose mA) := by
    intro j hj
    have := weight_comm hA hB hj
    have h' : (mA.choose j * (N - mA).choose (mB - j) : ℝ) * N.choose mA =
        (mB.choose j * (N - mB).choose (mA - j) : ℝ) * N.choose mB := by exact_mod_cast this
    field_simp
    linarith
  set c : ℝ := N.choose mB / N.choose mA with hc_def
  have hc : 0 < c := div_pos hcB hcA
  unfold extHypergeom
  rw [← hS]
  split_ifs with hk
  · have hnum : (mA.choose k * (N - mA).choose (mB - k) : ℝ) * exp (k * α) =
        c * ((mB.choose k * (N - mB).choose (mA - k) : ℝ) * exp (k * α)) := by
      rw [hw k hk]; ring
    have hden : ∑ j ∈ Icc (mA + mB - N) (min mA mB),
        (mA.choose j * (N - mA).choose (mB - j) : ℝ) * exp (j * α) =
          c * ∑ j ∈ Icc (mA + mB - N) (min mA mB),
            (mB.choose j * (N - mB).choose (mA - j) : ℝ) * exp (j * α) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [hw j hj]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hc.ne']
  · rfl

end Basic

/-! ### The urn model -/

section Urn

variable {N : ℕ}

/-- **The urn model of co-occurrence.** For natural numbers $N$, $m_A$ and reals $p_1$, $p_2$, the
urn model on the $N$ sites $\{0, 1, \dots, N - 1\}$ gives an outcome $(A, B)$, a pair of sets of
sites, the mass $\binom{N}{m_A}^{-1}\prod_{i}\pi_i(A, B)$ when $|A| = m_A$, and $0$ otherwise, where
the product runs over the $N$ sites, $\pi_i(A, B)$ is $p_1$ or $1 - p_1$ for a site $i \in A$ as
$i \in B$ or not, and $p_2$ or $1 - p_2$ for a site $i \notin A$ as $i \in B$ or not. For an event
$E$, a relation between the two sets, the value at $E$ is the sum of the masses of the outcomes
$(A, B)$ with $E(A, B)$. For $m_A \le N$ and $0 \le p_1, p_2 \le 1$ the masses are nonnegative and
sum to $1$, they are the probabilities of the outcomes in the model in which species $A$ occupies a
uniformly random set of $m_A$ sites and species $B$ then occupies each site independently, with
probability $p_1$ where $A$ is present and $p_2$ where it is not, and the value at $E$ is the
probability of $E$ in that model.

Source: introduced here, for the model of K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R
package for computing a novel metric of affinity in co-occurrence data that corrects for pervasive
errors in traditional indices", PLOS ONE 20(1) (2025), e0316650, section "The parameter", which is
defined there for two species, the second occupying a site with probability $p_1$ or $p_2$ as the
first is present there or not. -/
noncomputable def urnProb (N mA : ℕ) (p₁ p₂ : ℝ)
    (E : Finset (Fin N) → Finset (Fin N) → Prop) [DecidableRel E] : ℝ :=
  ∑ A ∈ (univ : Finset (Fin N)).powersetCard mA, ∑ B : Finset (Fin N),
    if E A B then (N.choose mA : ℝ)⁻¹ *
      ∏ i, (if i ∈ A then (if i ∈ B then p₁ else 1 - p₁) else (if i ∈ B then p₂ else 1 - p₂))
    else 0

-- The mass of an outcome, by the sizes of the four cells of the table.
private theorem site_prod (A B : Finset (Fin N)) (p₁ p₂ : ℝ) :
    ∏ i, (if i ∈ A then (if i ∈ B then p₁ else 1 - p₁) else (if i ∈ B then p₂ else 1 - p₂)) =
      p₁ ^ (B ∩ A).card * (1 - p₁) ^ (A.card - (B ∩ A).card) * p₂ ^ (B.card - (B ∩ A).card) *
        (1 - p₂) ^ (N - A.card - (B.card - (B ∩ A).card)) := by
  rw [Finset.prod_ite, Finset.prod_ite, Finset.prod_ite, prod_const, prod_const, prod_const,
    prod_const]
  have h1 : ((univ.filter fun i => i ∈ A).filter fun i => i ∈ B) = B ∩ A := by
    ext i; simp [and_comm]
  have h2 : ((univ.filter fun i => i ∈ A).filter fun i => i ∉ B).card = A.card - (B ∩ A).card := by
    have := card_filter_add_card_filter_not (s := univ.filter fun i => i ∈ A)
      (p := fun i => i ∈ B)
    rw [h1] at this
    have hA : (univ.filter fun i => i ∈ A) = A := by ext i; simp
    rw [hA] at this ⊢
    omega
  have h3 : ((univ.filter fun i => i ∉ A).filter fun i => i ∈ B).card =
      B.card - (B ∩ A).card := by
    have := card_filter_add_card_filter_not (s := B) (p := fun i => i ∈ A)
    have e1 : (B.filter fun i => i ∈ A) = B ∩ A := by ext i; simp
    have e2 : ((univ.filter fun i => i ∉ A).filter fun i => i ∈ B) = B.filter fun i => i ∉ A := by
      ext i; simp [and_comm]
    rw [e1] at this
    rw [e2]
    omega
  have h4 : ((univ.filter fun i => i ∉ A).filter fun i => i ∉ B).card =
      N - A.card - (B.card - (B ∩ A).card) := by
    have := card_filter_add_card_filter_not (s := univ.filter fun i => i ∉ A)
      (p := fun i => i ∈ B)
    have hc : (univ.filter fun i => i ∉ A).card = N - A.card := by
      rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ, Fintype.card_fin]
      congr 1
      have : (univ.filter fun i => i ∈ A) = A := by ext i; simp
      rw [this]
    rw [hc, h3] at this
    omega
  rw [h1, h2, h3, h4]
  ring

-- For a fixed `A` of size `m_A`, the mass of the outcomes with `|A ∩ B| = k` and `|B| = m_B`.
private theorem sum_B_joint {mA mB k : ℕ} (A : Finset (Fin N)) (hA : A.card = mA) (hk : k ≤ mB)
    (p₁ p₂ : ℝ) :
    ∑ B : Finset (Fin N), (if (A ∩ B).card = k ∧ B.card = mB then
      ∏ i, (if i ∈ A then (if i ∈ B then p₁ else 1 - p₁) else (if i ∈ B then p₂ else 1 - p₂))
      else 0) =
      (mA.choose k * (N - mA).choose (mB - k) : ℝ) *
        (p₁ ^ k * (1 - p₁) ^ (mA - k) * p₂ ^ (mB - k) * (1 - p₂) ^ (N - mA - (mB - k))) := by
  rw [← Finset.sum_filter]
  have hset : (univ.filter fun B : Finset (Fin N) => (A ∩ B).card = k ∧ B.card = mB) =
      ((univ : Finset (Fin N)).powersetCard mB).filter fun B => (B ∩ A).card = k := by
    ext B
    simp [mem_powersetCard, inter_comm, and_comm]
  rw [hset]
  have hconst : ∀ B ∈ ((univ : Finset (Fin N)).powersetCard mB).filter
      (fun B => (B ∩ A).card = k),
      ∏ i, (if i ∈ A then (if i ∈ B then p₁ else 1 - p₁) else (if i ∈ B then p₂ else 1 - p₂)) =
        p₁ ^ k * (1 - p₁) ^ (mA - k) * p₂ ^ (mB - k) * (1 - p₂) ^ (N - mA - (mB - k)) := by
    intro B hB
    rw [mem_filter, mem_powersetCard] at hB
    rw [site_prod, hB.2, hB.1.2, hA]
  rw [Finset.sum_congr rfl hconst, sum_const, nsmul_eq_mul,
    card_filter_powersetCard_inter_eq_choose (subset_univ A) hk, card_univ, Fintype.card_fin,
    hA]
  push_cast
  ring

-- The joint probability of `X = k` and `|B| = m_B`.
private theorem urnProb_joint {mA mB k : ℕ} (hA : mA ≤ N) (hk : k ≤ mB) (p₁ p₂ : ℝ) :
    urnProb N mA p₁ p₂ (fun A B => (A ∩ B).card = k ∧ B.card = mB) =
      (mA.choose k * (N - mA).choose (mB - k) : ℝ) *
        (p₁ ^ k * (1 - p₁) ^ (mA - k) * p₂ ^ (mB - k) * (1 - p₂) ^ (N - mA - (mB - k))) := by
  unfold urnProb
  have hc : (0 : ℝ) < N.choose mA := by exact_mod_cast Nat.choose_pos hA
  have hterm : ∀ A ∈ (univ : Finset (Fin N)).powersetCard mA,
      (∑ B : Finset (Fin N), if (A ∩ B).card = k ∧ B.card = mB then (N.choose mA : ℝ)⁻¹ *
        ∏ i, (if i ∈ A then (if i ∈ B then p₁ else 1 - p₁) else (if i ∈ B then p₂ else 1 - p₂))
        else 0) =
      (N.choose mA : ℝ)⁻¹ * ((mA.choose k * (N - mA).choose (mB - k) : ℝ) *
        (p₁ ^ k * (1 - p₁) ^ (mA - k) * p₂ ^ (mB - k) * (1 - p₂) ^ (N - mA - (mB - k)))) := by
    intro A hAm
    rw [mem_powersetCard] at hAm
    rw [← sum_B_joint A hAm.2 hk p₁ p₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, sum_const, nsmul_eq_mul, card_powersetCard, card_univ,
    Fintype.card_fin, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

-- The probability of `|B| = m_B`, summed over the values of `X`.
private theorem urnProb_marginal {mA mB : ℕ} (p₁ p₂ : ℝ) :
    urnProb N mA p₁ p₂ (fun _ B => B.card = mB) =
      ∑ j ∈ range (mB + 1), urnProb N mA p₁ p₂ (fun A B => (A ∩ B).card = j ∧ B.card = mB) := by
  unfold urnProb
  rw [eq_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases hB : B.card = mB
  · have hmem : (A ∩ B).card ∈ range (mB + 1) :=
      mem_range.2 (Nat.lt_succ_of_le (hB ▸ card_le_card inter_subset_right))
    simp only [hB, and_true, ite_true]
    rw [Finset.sum_ite_eq, ite_eq_left hmem]
  · simp [hB]

-- On the support, the site factor is a constant times `r ^ j`, with `r` the odds ratio.
private theorem site_factor_eq {mA mB j : ℕ} {p₁ p₂ : ℝ} (h₁ : 0 < p₁) (h₁' : p₁ < 1)
    (h₂ : 0 < p₂) (h₂' : p₂ < 1) (hj : j ∈ Icc (mA + mB - N) (min mA mB)) :
    p₁ ^ j * (1 - p₁) ^ (mA - j) * p₂ ^ (mB - j) * (1 - p₂) ^ (N - mA - (mB - j)) =
      (1 - p₁) ^ mA * p₂ ^ mB * (1 - p₂) ^ (N - mA) / (1 - p₂) ^ mB *
        (p₁ * (1 - p₂) / ((1 - p₁) * p₂)) ^ j := by
  rw [mem_Icc] at hj
  have hjA : j ≤ mA := le_trans hj.2 (min_le_left _ _)
  have hjB : j ≤ mB := le_trans hj.2 (min_le_right _ _)
  have hq₁ : (1 - p₁) ≠ 0 := by linarith
  have hq₂ : (1 - p₂) ≠ 0 := by linarith
  rw [pow_sub₀ _ hq₁ hjA, pow_sub₀ _ h₂.ne' hjB, pow_sub₀ _ hq₂ (by omega : mB - j ≤ N - mA),
    pow_sub₀ _ hq₂ hjB, div_pow, mul_pow, mul_pow]
  field_simp

private theorem urnProb_univ (N mA : ℕ) (hA : mA ≤ N) (p₁ p₂ : ℝ) :
    urnProb N mA p₁ p₂ (fun _ _ => True) = 1 := by
  unfold urnProb
  have hc : (0 : ℝ) < N.choose mA := by exact_mod_cast Nat.choose_pos hA
  have hA1 : ∀ A : Finset (Fin N), ∑ B : Finset (Fin N),
      ∏ i, (if i ∈ A then (if i ∈ B then p₁ else 1 - p₁) else (if i ∈ B then p₂ else 1 - p₂)) =
        1 := by
    intro A
    set a : Fin N → ℝ := fun i => if i ∈ A then p₁ else p₂
    set b : Fin N → ℝ := fun i => if i ∈ A then 1 - p₁ else 1 - p₂
    have hsplit : ∀ B : Finset (Fin N),
        ∏ i, (if i ∈ A then (if i ∈ B then p₁ else 1 - p₁) else (if i ∈ B then p₂ else 1 - p₂)) =
          (∏ i ∈ B, a i) * ∏ i ∈ univ \ B, b i := by
      intro B
      have : ∀ i, (if i ∈ A then (if i ∈ B then p₁ else 1 - p₁) else
          (if i ∈ B then p₂ else 1 - p₂)) = if i ∈ B then a i else b i := by
        intro i; simp only [a, b]; split_ifs <;> rfl
      rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_ite]
      congr 1
      · congr 1; ext i; simp
      · congr 1; ext i; simp
    have hab : ∀ i, a i + b i = 1 := fun i => by simp only [a, b]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun B _ => hsplit B, ← Finset.powerset_univ, ← Finset.prod_add,
      Finset.prod_congr rfl fun i _ => hab i, prod_const_one]
  have hterm : ∀ A ∈ (univ : Finset (Fin N)).powersetCard mA,
      (∑ B : Finset (Fin N), if True then (N.choose mA : ℝ)⁻¹ *
        ∏ i, (if i ∈ A then (if i ∈ B then p₁ else 1 - p₁) else (if i ∈ B then p₂ else 1 - p₂))
        else 0) = (N.choose mA : ℝ)⁻¹ := by
    intro A _
    simp only [ite_true]
    rw [← Finset.mul_sum, hA1 A, mul_one]
  rw [Finset.sum_congr rfl hterm, sum_const, nsmul_eq_mul, card_powersetCard, card_univ,
    Fintype.card_fin, mul_inv_cancel₀ hc.ne']

private theorem urn_conditional_law' {mA mB : ℕ} (hA : mA ≤ N) (hB : mB ≤ N) {p₁ p₂ : ℝ}
    (h₁ : 0 < p₁)
    (h₁' : p₁ < 1) (h₂ : 0 < p₂) (h₂' : p₂ < 1) (k : ℕ) :
    urnProb N mA p₁ p₂ (fun A B => (A ∩ B).card = k ∧ B.card = mB) /
        urnProb N mA p₁ p₂ (fun _ B => B.card = mB) =
      extHypergeom N mA mB (log (p₁ * (1 - p₂) / (p₂ * (1 - p₁)))) k := by
  set α := log (p₁ * (1 - p₂) / (p₂ * (1 - p₁))) with hα
  set r := p₁ * (1 - p₂) / ((1 - p₁) * p₂) with hr
  have hrpos : 0 < r := by
    have : 0 < 1 - p₁ := by linarith
    have : 0 < 1 - p₂ := by linarith
    positivity
  have hexp : exp α = r := by
    rw [hα, exp_log (by rw [show p₂ * (1 - p₁) = (1 - p₁) * p₂ by ring]; exact hrpos)]
    rw [hr]; ring
  set K := (1 - p₁) ^ mA * p₂ ^ mB * (1 - p₂) ^ (N - mA) / (1 - p₂) ^ mB with hK
  have hKpos : 0 < K := by
    have : 0 < 1 - p₁ := by linarith
    have : 0 < 1 - p₂ := by linarith
    positivity
  set L := mA + mB - N
  set U := min mA mB
  -- the joint probabilities on the support
  have hjoint : ∀ j ∈ Icc L U, urnProb N mA p₁ p₂ (fun A B => (A ∩ B).card = j ∧ B.card = mB) =
      K * ((mA.choose j * (N - mA).choose (mB - j) : ℝ) * exp (j * α)) := by
    intro j hj
    have hjB : j ≤ mB := le_trans (mem_Icc.1 hj).2 (min_le_right _ _)
    rw [urnProb_joint hA hjB, site_factor_eq h₁ h₁' h₂ h₂' hj, exp_nat_mul, hexp]
    ring
  have hzero : ∀ j ∈ range (mB + 1), j ∉ Icc L U →
      urnProb N mA p₁ p₂ (fun A B => (A ∩ B).card = j ∧ B.card = mB) = 0 := by
    intro j hj hj'
    rw [urnProb_joint hA (Nat.lt_succ_iff.1 (mem_range.1 hj)), weight_eq_zero hA
      (Nat.lt_succ_iff.1 (mem_range.1 hj)) hj', zero_mul]
  have hmarg : urnProb N mA p₁ p₂ (fun _ B => B.card = mB) =
      K * ∑ j ∈ Icc L U, (mA.choose j * (N - mA).choose (mB - j) : ℝ) * exp (j * α) := by
    rw [urnProb_marginal, ← Finset.sum_subset (fun j hj => mem_range.2
      (Nat.lt_succ_of_le (le_trans (mem_Icc.1 hj).2 (min_le_right _ _)))) hzero,
      Finset.sum_congr rfl hjoint, Finset.mul_sum]
  have hden := denom_pos hA hB α
  rw [hmarg]
  unfold extHypergeom
  split_ifs with hk
  · rw [hjoint k hk, mul_div_mul_left _ _ hKpos.ne']
  · by_cases hkB : k ≤ mB
    · rw [hzero k (mem_range.2 (Nat.lt_succ_of_le hkB)) hk, zero_div]
    · have : urnProb N mA p₁ p₂ (fun A B => (A ∩ B).card = k ∧ B.card = mB) = 0 := by
        unfold urnProb
        refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ => ?_
        rw [ite_eq_right_iff]
        rintro ⟨h1, h2⟩
        have := card_le_card (inter_subset_right : A ∩ B ⊆ B)
        omega
      rw [this, zero_div]

/-- **Co-occurrence counts follow the extended hypergeometric law.** Let $m_A, m_B \le N$ and
$0 < p_1, p_2 < 1$. In the urn model on $N$ sites, where species $A$ occupies a uniformly random set
of $m_A$ sites and species $B$ then occupies each site independently, with probability $p_1$ where
$A$ is present and $p_2$ where it is not, let $X = |A \cap B|$ be the number of sites that both
species occupy, and let $\alpha = \log\frac{p_1(1-p_2)}{p_2(1-p_1)}$. For a real $a$ and a natural
number $k$ let $Q_a(k)$ be the extended hypergeometric probability
$\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{ka} / \sum_{j=L}^{U}\binom{m_A}{j}\binom{N-m_A}{m_B-j}e^{ja}$
for $L \le k \le U$, with $L = \max(m_A + m_B - N, 0)$ and $U = \min(m_A, m_B)$, and $0$ for other
$k$. Then:

- the masses of the urn model sum to $1$;
- for every $k$, $P(X = k \mid |B| = m_B)$, the probability of $X = k$ and $|B| = m_B$ divided by
  that of $|B| = m_B$, is $Q_\alpha(k)$;
- for $0 < q_1, q_2 < 1$ with $\log\frac{q_1(1-q_2)}{q_2(1-q_1)} = \alpha$, the urn model with $q_1$
  and $q_2$ in place of $p_1$ and $p_2$ has the same conditional probabilities
  $P(X = k \mid |B| = m_B)$;
- for $0 < q_1, q_2 < 1$, in the urn model with the roles of the species swapped, where $B$ occupies
  a uniformly random set of $m_B$ sites and $A$ then occupies each site independently, with
  probability $q_1$ where $B$ is present and $q_2$ where it is not, $P(X = k \mid |A| = m_A)$ is
  $Q_{\alpha'}(k)$ for every $k$, with $\alpha' = \log\frac{q_1(1-q_2)}{q_2(1-q_1)}$.

Source: K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric
of affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS
ONE 20(1) (2025), e0316650, section "The parameter", (1) and (2), which states, for this urn model,
that the conditional distribution of $X$ given $m_B$ is the extended hypergeometric distribution
(2), that it depends on $p_1$ and $p_2$ only through the log odds ratio (1), and that it is the same
with the roles of the two species reversed; the proofs are derived here. -/
theorem urn_conditional_law {mA mB : ℕ} (hA : mA ≤ N) (hB : mB ≤ N) {p₁ p₂ : ℝ} (h₁ : 0 < p₁)
    (h₁' : p₁ < 1) (h₂ : 0 < p₂) (h₂' : p₂ < 1) :
    urnProb N mA p₁ p₂ (fun _ _ => True) = 1 ∧
    (∀ k, urnProb N mA p₁ p₂ (fun A B => (A ∩ B).card = k ∧ B.card = mB) /
        urnProb N mA p₁ p₂ (fun _ B => B.card = mB) =
      extHypergeom N mA mB (log (p₁ * (1 - p₂) / (p₂ * (1 - p₁)))) k) ∧
    (∀ {q₁ q₂ : ℝ}, 0 < q₁ → q₁ < 1 → 0 < q₂ → q₂ < 1 →
      log (q₁ * (1 - q₂) / (q₂ * (1 - q₁))) = log (p₁ * (1 - p₂) / (p₂ * (1 - p₁))) →
      ∀ k, urnProb N mA q₁ q₂ (fun A B => (A ∩ B).card = k ∧ B.card = mB) /
          urnProb N mA q₁ q₂ (fun _ B => B.card = mB) =
        urnProb N mA p₁ p₂ (fun A B => (A ∩ B).card = k ∧ B.card = mB) /
          urnProb N mA p₁ p₂ (fun _ B => B.card = mB)) ∧
    (∀ {q₁ q₂ : ℝ}, 0 < q₁ → q₁ < 1 → 0 < q₂ → q₂ < 1 →
      ∀ k, urnProb N mB q₁ q₂ (fun B A => (B ∩ A).card = k ∧ A.card = mA) /
          urnProb N mB q₁ q₂ (fun _ A => A.card = mA) =
        extHypergeom N mA mB (log (q₁ * (1 - q₂) / (q₂ * (1 - q₁)))) k) := by
  refine ⟨urnProb_univ N mA hA p₁ p₂, urn_conditional_law' hA hB h₁ h₁' h₂ h₂',
    fun hq₁ hq₁' hq₂ hq₂' hα k => ?_, fun hq₁ hq₁' hq₂ hq₂' k => ?_⟩
  · rw [urn_conditional_law' hA hB hq₁ hq₁' hq₂ hq₂', urn_conditional_law' hA hB h₁ h₁' h₂ h₂', hα]
  · rw [urn_conditional_law' hB hA hq₁ hq₁' hq₂ hq₂', extHypergeom_comm hB hA]

end Urn

/-! ### The log-linear parameters of a 2 × 2 table -/

/-- **The log odds ratio and the interaction term of a log-linear model.** Let $0 < p_1, p_2 < 1$,
$\alpha = \log\frac{p_1(1-p_2)}{p_2(1-p_1)}$ and $s_1, s_2 > 0$. Then:

- the $2 \times 2$ table with rows $(s_1 p_1, s_1(1 - p_1))$ and $(s_2 p_2, s_2(1 - p_2))$ has log
  odds ratio $\alpha$;
- for every $2 \times 2$ table $(\mu_{ij})_{i,j \in \{1,2\}}$ of positive reals and all reals
  $\lambda$, $\lambda^A_i$, $\lambda^B_j$, $\lambda^{AB}_{ij}$ with
  $\log\mu_{ij} = \lambda + \lambda^A_i + \lambda^B_j + \lambda^{AB}_{ij}$ for all $i, j$, the log
  odds ratio $\log\frac{\mu_{11}\mu_{22}}{\mu_{12}\mu_{21}}$ is
  $\lambda^{AB}_{11} + \lambda^{AB}_{22} - \lambda^{AB}_{12} - \lambda^{AB}_{21}$;
- under the sum-to-zero constraints, $\sum_j \lambda^{AB}_{ij} = 0$ for each $i$ and
  $\sum_i \lambda^{AB}_{ij} = 0$ for each $j$, $\lambda^{AB}_{11}$ is a quarter of the log odds
  ratio;
- under the indicator coding, $\lambda^{AB}_{ij} = 0$ unless $i = j = 1$, $\lambda^{AB}_{11}$ is the
  log odds ratio.

Source: K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric
of affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS
ONE 20(1) (2025), e0316650, section "The parameter", which relates the log odds ratio (1) to the
row-column interaction parameter of log-linear models on a $2 \times 2$ table; the identities and
their proofs are derived here.

Source: A. Agresti, *Categorical Data Analysis*, 2nd ed., Wiley (2002), Section 8.1 (not read). -/
theorem logLinear_odds_ratio {p₁ p₂ s₁ s₂ : ℝ} (h₁ : 0 < p₁) (h₁' : p₁ < 1) (h₂ : 0 < p₂)
    (h₂' : p₂ < 1) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    log (oddsRatio ![![s₁ * p₁, s₁ * (1 - p₁)], ![s₂ * p₂, s₂ * (1 - p₂)]]) =
      log (p₁ * (1 - p₂) / (p₂ * (1 - p₁))) ∧
    ∀ (μ : Fin 2 → Fin 2 → ℝ), (∀ i j, 0 < μ i j) → ∀ (lam : ℝ) (a b : Fin 2 → ℝ)
      (c : Fin 2 → Fin 2 → ℝ), (∀ i j, log (μ i j) = lam + a i + b j + c i j) →
      log (oddsRatio μ) = c 0 0 + c 1 1 - c 0 1 - c 1 0 ∧
      ((∀ i, ∑ j, c i j = 0) → (∀ j, ∑ i, c i j = 0) → c 0 0 = log (oddsRatio μ) / 4) ∧
      ((∀ i j, (i ≠ 0 ∨ j ≠ 0) → c i j = 0) → c 0 0 = log (oddsRatio μ)) := by
  have hq₁ : 0 < 1 - p₁ := by linarith
  have hq₂ : 0 < 1 - p₂ := by linarith
  refine ⟨?_, fun μ hμ lam a b c h => ?_⟩
  · congr 1
    simp only [oddsRatio, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
  have hor : oddsRatio μ = μ 0 0 * μ 1 1 / (μ 0 1 * μ 1 0) := by
    unfold oddsRatio; ring
  have hlog : log (oddsRatio μ) = c 0 0 + c 1 1 - c 0 1 - c 1 0 := by
    rw [hor, log_div (mul_pos (hμ 0 0) (hμ 1 1)).ne' (mul_pos (hμ 0 1) (hμ 1 0)).ne',
      log_mul (hμ 0 0).ne' (hμ 1 1).ne', log_mul (hμ 0 1).ne' (hμ 1 0).ne', h, h, h, h]
    ring
  refine ⟨hlog, fun hr hc => ?_, fun hi => ?_⟩
  · have r0 := hr 0
    have r1 := hr 1
    have c0 := hc 0
    simp only [Fin.sum_univ_two] at r0 r1 c0
    rw [hlog]
    linarith
  · rw [hlog, hi 1 1 (Or.inl (by decide)), hi 0 1 (Or.inr (by decide)),
      hi 1 0 (Or.inl (by decide))]
    ring

/-! ### The distribution function -/

section CDF

variable {N mA mB : ℕ}

-- The tilted weight of `j`.
private noncomputable def tw (N mA mB : ℕ) (α : ℝ) (j : ℕ) : ℝ :=
  (mA.choose j * (N - mA).choose (mB - j) : ℝ) * exp (j * α)

private theorem tw_pos (hA : mA ≤ N) (α : ℝ) {j : ℕ} (hj : j ∈ Icc (mA + mB - N) (min mA mB)) :
    0 < tw N mA mB α j :=
  mul_pos (weight_pos hA hj) (exp_pos _)

private theorem tw_nonneg (α : ℝ) (j : ℕ) : 0 ≤ tw N mA mB α j := by
  unfold tw; positivity

-- The distribution function as a ratio of tilted weights.
private theorem cdf_eq (x : ℕ) (α : ℝ) :
    ∑ k ∈ range (x + 1), extHypergeom N mA mB α k =
      (∑ j ∈ (Icc (mA + mB - N) (min mA mB)).filter (· ≤ x), tw N mA mB α j) /
        ∑ j ∈ Icc (mA + mB - N) (min mA mB), tw N mA mB α j := by
  rw [Finset.sum_div]
  have h1 : ∑ k ∈ range (x + 1), extHypergeom N mA mB α k =
      ∑ k ∈ (range (x + 1)).filter (· ∈ Icc (mA + mB - N) (min mA mB)),
        extHypergeom N mA mB α k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold extHypergeom
    split_ifs <;> rfl
  rw [h1]
  have h2 : (range (x + 1)).filter (· ∈ Icc (mA + mB - N) (min mA mB)) =
      (Icc (mA + mB - N) (min mA mB)).filter (· ≤ x) := by
    ext k; simp [and_comm]
  rw [h2]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [mem_filter] at hk
  rw [extHypergeom, ite_eq_left hk.1]
  rfl

-- The tilted weights split at `x`.
private theorem sum_tw_split (x : ℕ) (α : ℝ) :
    ∑ j ∈ Icc (mA + mB - N) (min mA mB), tw N mA mB α j =
      ∑ j ∈ (Icc (mA + mB - N) (min mA mB)).filter (· ≤ x), tw N mA mB α j +
        ∑ j ∈ (Icc (mA + mB - N) (min mA mB)).filter (fun j => ¬ j ≤ x), tw N mA mB α j :=
  (Finset.sum_filter_add_sum_filter_not _ _ _).symm

private theorem cdf_strictAnti (hA : mA ≤ N) {x : ℕ} (hLx : mA + mB - N ≤ x)
    (hxU : x < min mA mB) :
    StrictAnti fun α => ∑ k ∈ range (x + 1), extHypergeom N mA mB α k := by
  intro α β hαβ
  simp only
  set S := Icc (mA + mB - N) (min mA mB)
  set P := fun γ => ∑ j ∈ S.filter (· ≤ x), tw N mA mB γ j
  set Q := fun γ => ∑ j ∈ S.filter (fun j => ¬ j ≤ x), tw N mA mB γ j
  have hLS : mA + mB - N ∈ S.filter (· ≤ x) := mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, by omega⟩, hLx⟩
  have hUS : min mA mB ∈ S.filter (fun j => ¬ j ≤ x) :=
    mem_filter.2 ⟨mem_Icc.2 ⟨by omega, le_rfl⟩, by omega⟩
  have hPpos : ∀ γ, 0 < P γ := fun γ => Finset.sum_pos' (fun j _ => tw_nonneg γ j)
    ⟨_, hLS, tw_pos hA γ (mem_filter.1 hLS).1⟩
  have hQpos : ∀ γ, 0 < Q γ := fun γ => Finset.sum_pos' (fun j _ => tw_nonneg γ j)
    ⟨_, hUS, tw_pos hA γ (mem_filter.1 hUS).1⟩
  rw [cdf_eq, cdf_eq, sum_tw_split x α, sum_tw_split x β]
  change P β / (P β + Q β) < P α / (P α + Q α)
  rw [div_lt_div_iff₀ (by linarith [hPpos β, hQpos β]) (by linarith [hPpos α, hQpos α])]
  -- `P β Q α < P α Q β`
  have key : P β * Q α < P α * Q β := by
    simp only [P, Q, Finset.sum_mul_sum]
    rw [← sub_pos, ← Finset.sum_sub_distrib]
    refine Finset.sum_pos' (fun j hj => ?_) ⟨_, hLS, ?_⟩
    · rw [← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun k hk => ?_
      rw [mem_filter] at hj hk
      have hjk : (j : ℝ) < k := by exact_mod_cast (show j < k by omega)
      unfold tw
      have h1 : exp (j * α) * exp (k * β) ≥ exp (j * β) * exp (k * α) := by
        rw [← exp_add, ← exp_add]
        exact exp_le_exp.2 (by nlinarith)
      have hw : 0 ≤ (mA.choose j * (N - mA).choose (mB - j) : ℝ) *
          (mA.choose k * (N - mA).choose (mB - k) : ℝ) := by positivity
      nlinarith [hw, h1]
    · rw [← Finset.sum_sub_distrib]
      refine Finset.sum_pos' (fun k hk => ?_) ⟨_, hUS, ?_⟩
      · rw [mem_filter] at hk
        have hjk : ((mA + mB - N : ℕ) : ℝ) < k := by exact_mod_cast (show mA + mB - N < k by omega)
        unfold tw
        have h1 : exp ((mA + mB - N : ℕ) * α) * exp (k * β) ≥
            exp ((mA + mB - N : ℕ) * β) * exp (k * α) := by
          rw [← exp_add, ← exp_add]
          exact exp_le_exp.2 (by nlinarith)
        have hw : 0 ≤ (mA.choose (mA + mB - N) * (N - mA).choose (mB - (mA + mB - N)) : ℝ) *
            (mA.choose k * (N - mA).choose (mB - k) : ℝ) := by positivity
        nlinarith [hw, h1]
      · have hjk : ((mA + mB - N : ℕ) : ℝ) < (min mA mB : ℕ) := by
          exact_mod_cast (show mA + mB - N < min mA mB by omega)
        unfold tw
        have h1 : exp ((mA + mB - N : ℕ) * α) * exp ((min mA mB : ℕ) * β) >
            exp ((mA + mB - N : ℕ) * β) * exp ((min mA mB : ℕ) * α) := by
          rw [← exp_add, ← exp_add]
          exact exp_lt_exp.2 (by nlinarith)
        have hw : 0 < (mA.choose (mA + mB - N) * (N - mA).choose (mB - (mA + mB - N)) : ℝ) *
            (mA.choose (min mA mB) * (N - mA).choose (mB - min mA mB) : ℝ) :=
          mul_pos (weight_pos hA (mem_filter.1 hLS).1) (weight_pos hA (mem_filter.1 hUS).1)
        nlinarith [hw, h1]
  nlinarith [key]

-- The ratio of two tilted weights.
private theorem tw_div (hA : mA ≤ N) (α : ℝ) {j k : ℕ} (hk : k ∈ Icc (mA + mB - N) (min mA mB)) :
    tw N mA mB α j / tw N mA mB α k =
      (mA.choose j * (N - mA).choose (mB - j) : ℝ) / (mA.choose k * (N - mA).choose (mB - k)) *
        exp (((j : ℝ) - k) * α) := by
  have := weight_pos hA hk
  unfold tw
  rw [sub_mul, exp_sub]
  field_simp

private theorem cdf_continuous (hA : mA ≤ N) (hB : mB ≤ N) (x : ℕ) :
    Continuous fun α => ∑ k ∈ range (x + 1), extHypergeom N mA mB α k := by
  simp only [cdf_eq]
  refine Continuous.div ?_ ?_ fun α => (denom_pos hA hB α).ne'
  · exact continuous_finsetSum _ fun j _ => continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  · exact continuous_finsetSum _ fun j _ => continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))

private theorem cdf_tendsto_atBot (hA : mA ≤ N) {x : ℕ} (hLx : mA + mB - N ≤ x) (hB : mB ≤ N) :
    Tendsto (fun α => ∑ k ∈ range (x + 1), extHypergeom N mA mB α k) atBot (𝓝 1) := by
  set S := Icc (mA + mB - N) (min mA mB)
  set L := mA + mB - N
  have hLS : L ∈ S := mem_Icc.2 ⟨le_rfl, by omega⟩
  have hLP : L ∈ S.filter (· ≤ x) := mem_filter.2 ⟨hLS, hLx⟩
  -- `1 - F = Q / S ≤ Q / tw L`
  have hbound : ∀ α, 0 ≤ 1 - ∑ k ∈ range (x + 1), extHypergeom N mA mB α k ∧
      1 - ∑ k ∈ range (x + 1), extHypergeom N mA mB α k ≤
        ∑ k ∈ S.filter (fun j => ¬ j ≤ x), tw N mA mB α k / tw N mA mB α L := by
    intro α
    have hden : 0 < ∑ j ∈ S, tw N mA mB α j := denom_pos hA hB α
    have hP : tw N mA mB α L ≤ ∑ j ∈ S.filter (· ≤ x), tw N mA mB α j :=
      Finset.single_le_sum (fun j _ => tw_nonneg α j) hLP
    have hQ : 0 ≤ ∑ j ∈ S.filter (fun j => ¬ j ≤ x), tw N mA mB α j :=
      Finset.sum_nonneg fun j _ => tw_nonneg α j
    have hL := tw_pos hA α hLS
    rw [cdf_eq]
    change 0 ≤ 1 - (∑ j ∈ S.filter (· ≤ x), tw N mA mB α j) / ∑ j ∈ S, tw N mA mB α j ∧ _
    have hsplit := sum_tw_split (N := N) (mA := mA) (mB := mB) x α
    change ∑ j ∈ S, tw N mA mB α j = _ at hsplit
    constructor
    · rw [sub_nonneg, div_le_one hden]
      linarith
    · rw [← Finset.sum_div]
      have h1 : 1 - (∑ j ∈ S.filter (· ≤ x), tw N mA mB α j) / ∑ j ∈ S, tw N mA mB α j =
          (∑ j ∈ S.filter (fun j => ¬ j ≤ x), tw N mA mB α j) / ∑ j ∈ S, tw N mA mB α j := by
        have hS0 : ∑ j ∈ S, tw N mA mB α j ≠ 0 := hden.ne'
        field_simp
        linarith
      rw [h1]
      apply div_le_div_of_nonneg_left hQ hL
      linarith
  have hlim : Tendsto (fun α => ∑ k ∈ S.filter (fun j => ¬ j ≤ x),
      tw N mA mB α k / tw N mA mB α L) atBot (𝓝 0) := by
    have : ∀ k ∈ S.filter (fun j => ¬ j ≤ x), Tendsto (fun α => tw N mA mB α k / tw N mA mB α L)
        atBot (𝓝 0) := by
      intro k hk
      rw [mem_filter] at hk
      have hkL : (0 : ℝ) < (k : ℝ) - L := by
        have : L < k := by omega
        have : (L : ℝ) < k := by exact_mod_cast this
        linarith
      simp only [tw_div hA _ hLS]
      have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hkL)).const_mul
        ((mA.choose k * (N - mA).choose (mB - k) : ℝ) / (mA.choose L * (N - mA).choose (mB - L)))
      simpa using this
    simpa using tendsto_finsetSum _ this
  have hlim' : Tendsto (fun α => 1 - ∑ k ∈ range (x + 1), extHypergeom N mA mB α k) atBot
      (𝓝 0) :=
    squeeze_zero (fun α => (hbound α).1) (fun α => (hbound α).2) hlim
  have := hlim'.const_sub 1
  simpa using this

private theorem cdf_tendsto_atTop (hA : mA ≤ N) (hB : mB ≤ N) {x : ℕ} (hxU : x < min mA mB) :
    Tendsto (fun α => ∑ k ∈ range (x + 1), extHypergeom N mA mB α k) atTop (𝓝 0) := by
  set S := Icc (mA + mB - N) (min mA mB)
  set U := min mA mB
  have hUS : U ∈ S := mem_Icc.2 ⟨by omega, le_rfl⟩
  have hUQ : U ∈ S.filter (fun j => ¬ j ≤ x) := mem_filter.2 ⟨hUS, by omega⟩
  have hbound : ∀ α, 0 ≤ ∑ k ∈ range (x + 1), extHypergeom N mA mB α k ∧
      ∑ k ∈ range (x + 1), extHypergeom N mA mB α k ≤
        ∑ k ∈ S.filter (· ≤ x), tw N mA mB α k / tw N mA mB α U := by
    intro α
    refine ⟨Finset.sum_nonneg fun k _ => extHypergeom_nonneg _ _ _ _ _, ?_⟩
    have hden := denom_pos hA hB α
    have hQ : tw N mA mB α U ≤ ∑ j ∈ S.filter (fun j => ¬ j ≤ x), tw N mA mB α j :=
      Finset.single_le_sum (fun j _ => tw_nonneg α j) hUQ
    have hP : 0 ≤ ∑ j ∈ S.filter (· ≤ x), tw N mA mB α j :=
      Finset.sum_nonneg fun j _ => tw_nonneg α j
    have hU := tw_pos hA α hUS
    have hsplit := sum_tw_split (N := N) (mA := mA) (mB := mB) x α
    change ∑ j ∈ S, tw N mA mB α j = _ at hsplit
    rw [cdf_eq, ← Finset.sum_div]
    apply div_le_div_of_nonneg_left hP hU
    linarith
  have hlim : Tendsto (fun α => ∑ k ∈ S.filter (· ≤ x), tw N mA mB α k / tw N mA mB α U)
      atTop (𝓝 0) := by
    have : ∀ k ∈ S.filter (· ≤ x), Tendsto (fun α => tw N mA mB α k / tw N mA mB α U)
        atTop (𝓝 0) := by
      intro k hk
      rw [mem_filter] at hk
      have hkU : (k : ℝ) - U < 0 := by
        have : k < U := by omega
        have : (k : ℝ) < U := by exact_mod_cast this
        linarith
      simp only [tw_div hA _ hUS]
      have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hkU)).const_mul
        ((mA.choose k * (N - mA).choose (mB - k) : ℝ) / (mA.choose U * (N - mA).choose (mB - U)))
      simpa using this
    simpa using tendsto_finsetSum _ this
  exact squeeze_zero (fun α => (hbound α).1) (fun α => (hbound α).2) hlim

-- The distribution function is antitone in `α` for every `x`.
private theorem cdf_antitone (hA : mA ≤ N) (hB : mB ≤ N) (x : ℕ) :
    Antitone fun α => ∑ k ∈ range (x + 1), extHypergeom N mA mB α k := by
  intro α β hαβ
  simp only
  set S := Icc (mA + mB - N) (min mA mB)
  set P := fun γ => ∑ j ∈ S.filter (· ≤ x), tw N mA mB γ j
  set Q := fun γ => ∑ j ∈ S.filter (fun j => ¬ j ≤ x), tw N mA mB γ j
  have hS : ∀ γ, 0 < P γ + Q γ := fun γ => by
    have h := denom_pos hA hB γ
    have hsplit := sum_tw_split (N := N) (mA := mA) (mB := mB) x γ
    change ∑ j ∈ S, tw N mA mB γ j = P γ + Q γ at hsplit
    rw [← hsplit]; exact h
  have hP : ∀ γ, 0 ≤ P γ := fun γ => Finset.sum_nonneg fun j _ => tw_nonneg γ j
  have hQ : ∀ γ, 0 ≤ Q γ := fun γ => Finset.sum_nonneg fun j _ => tw_nonneg γ j
  rw [cdf_eq, cdf_eq, sum_tw_split x α, sum_tw_split x β]
  change P β / (P β + Q β) ≤ P α / (P α + Q α)
  rw [div_le_div_iff₀ (hS β) (hS α)]
  have key : P β * Q α ≤ P α * Q β := by
    simp only [P, Q, Finset.sum_mul_sum]
    rw [← sub_nonneg, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun j hj => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun k hk => ?_
    rw [mem_filter] at hj hk
    have hjk : (j : ℝ) ≤ k := by exact_mod_cast (show j ≤ k by omega)
    unfold tw
    have h1 : exp (j * α) * exp (k * β) ≥ exp (j * β) * exp (k * α) := by
      rw [← exp_add, ← exp_add]
      exact exp_le_exp.2 (by nlinarith)
    have hw : 0 ≤ (mA.choose j * (N - mA).choose (mB - j) : ℝ) *
        (mA.choose k * (N - mA).choose (mB - k) : ℝ) := by positivity
    nlinarith [hw, h1]
  nlinarith [key, hP α, hP β, hQ α, hQ β]

-- The probabilities off the support vanish, and the support carries mass one.
private theorem extHypergeom_eq_zero {α : ℝ} {k : ℕ} (hk : k ∉ Icc (mA + mB - N) (min mA mB)) :
    extHypergeom N mA mB α k = 0 := by
  simp [extHypergeom, hk]

private theorem sum_range_add_sum_Icc (hA : mA ≤ N) (hB : mB ≤ N) (x : ℕ) (α : ℝ) :
    ∑ k ∈ range x, extHypergeom N mA mB α k +
      ∑ k ∈ Icc x (min mA mB), extHypergeom N mA mB α k = 1 := by
  have hdisj : Disjoint (range x) (Icc x (min mA mB)) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    rw [mem_range] at hk
    rw [mem_Icc] at hk'
    omega
  rw [← Finset.sum_union hdisj, ← sum_extHypergeom hA hB α]
  symm
  refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => extHypergeom_eq_zero hk)
  rw [mem_Icc] at hk
  rw [mem_union, mem_range, mem_Icc]
  omega

-- `P(X ≥ x)` is monotone in `α`.
private theorem upper_monotone (hA : mA ≤ N) (hB : mB ≤ N) (x : ℕ) :
    Monotone fun α => ∑ k ∈ Icc x (min mA mB), extHypergeom N mA mB α k := by
  intro α β hαβ
  simp only
  have h1 := sum_range_add_sum_Icc hA hB x α
  have h2 := sum_range_add_sum_Icc hA hB x β
  rcases x with _ | y
  · simp only [range_zero, sum_empty, zero_add] at h1 h2
    rw [h1, h2]
  · have := cdf_antitone hA hB y hαβ
    simp only at this
    linarith

-- The value `p ∈ (0, 1)` is taken once.
private theorem existsUnique_cdf_eq (hA : mA ≤ N) (hB : mB ≤ N) {x : ℕ} (hLx : mA + mB - N ≤ x)
    (hxU : x < min mA mB) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃! a, ∑ k ∈ range (x + 1), extHypergeom N mA mB a k = p := by
  have hanti := cdf_strictAnti hA hLx hxU
  have h1 := (cdf_tendsto_atBot hA hLx hB).eventually (lt_mem_nhds hp1)
  have h2 := (cdf_tendsto_atTop hA hB hxU).eventually (gt_mem_nhds hp0)
  obtain ⟨a₁, ha₁⟩ := h1.exists
  obtain ⟨a₂, ha₂⟩ := h2.exists
  have hle : a₁ ≤ a₂ := by
    by_contra h
    have := hanti (lt_of_not_ge h)
    simp only at this ha₁ ha₂
    linarith
  obtain ⟨a, -, ha⟩ := intermediate_value_Icc' hle (cdf_continuous hA hB x).continuousOn
    ⟨ha₂.le, ha₁.le⟩
  exact ⟨a, ha, fun a' ha' => hanti.injective (ha'.trans ha.symm)⟩

end CDF

/-! ### The distribution function, the median interval and the extreme counts -/

section Results

variable {N mA mB : ℕ}

/-- **The distribution function decreases strictly in the affinity.** Let $m_A, m_B \le N$,
$L = \max(m_A + m_B - N, 0)$ and $U = \min(m_A, m_B)$, and for a real $a$ and a natural number $x$
let $F(x, a) = \sum_{k \le x} P_a(X = k)$, where $P_a(X = k)$ is the extended hypergeometric
probability
$\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{ka} / \sum_{j=L}^{U}\binom{m_A}{j}\binom{N-m_A}{m_B-j}e^{ja}$
of $k$ for $L \le k \le U$ and $0$ for other $k$. For every natural number $x$ with $L \le x < U$,
the function $a \mapsto F(x, a)$ is strictly decreasing, tends to $1$ as $a \to -\infty$ and tends
to $0$ as $a \to \infty$.

Source: K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric
of affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS
ONE 20(1) (2025), e0316650, section "Advances: The median interval", which states this for
$L < x < U$; the proof is derived here. -/
theorem cdf_strictAnti_tendsto (hA : mA ≤ N) (hB : mB ≤ N) {x : ℕ} (hLx : mA + mB - N ≤ x)
    (hxU : x < min mA mB) :
    StrictAnti (fun α => ∑ k ∈ range (x + 1), extHypergeom N mA mB α k) ∧
      Tendsto (fun α => ∑ k ∈ range (x + 1), extHypergeom N mA mB α k) atBot (𝓝 1) ∧
      Tendsto (fun α => ∑ k ∈ range (x + 1), extHypergeom N mA mB α k) atTop (𝓝 0) :=
  ⟨cdf_strictAnti hA hLx hxU, cdf_tendsto_atBot hA hLx hB, cdf_tendsto_atTop hA hB hxU⟩

/-- **The median interval.** Let $m_A, m_B \le N$, $L = \max(m_A + m_B - N, 0)$ and
$U = \min(m_A, m_B)$, and for a real $a$ and a natural number $x$ let
$F(x, a) = \sum_{k \le x} P_a(X = k)$, where $P_a(X = k)$ is the extended hypergeometric probability
$\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{ka} / \sum_{j=L}^{U}\binom{m_A}{j}\binom{N-m_A}{m_B-j}e^{ja}$
of $k$ for $L \le k \le U$ and $0$ for other $k$, and $G(x, a) = \sum_{k=x}^{U} P_a(X = k)$. Call
$x$ a median of $X$ under $a$ when $F(x, a) \ge 1/2$ and $G(x, a) \ge 1/2$. For every natural number
$x$ with $L < x < U$:

- there are unique reals $a_-$ and $a_+$ with $F(x - 1, a_-) = 1/2$ and $F(x, a_+) = 1/2$, and
  $a_- < a_+$;
- for every real $a$, $x$ is a median of $X$ under $a$ exactly when $F(x, a) \ge 1/2$ and
  $F(x - 1, a) \le 1/2$;
- the set of the $a$ under which $x$ is a median of $X$ is the closed interval $[a_-, a_+]$, and its
  interior is the open interval $(a_-, a_+)$.

Source: K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric
of affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS
ONE 20(1) (2025), e0316650, section "Advances: The median interval", (3), which states, for
$L < x < U$, that the largest open interval of the parameters under which $x$ is a quantile of order
$p$ is $(F(x-1,\cdot)^{-1}(p), F(x,\cdot)^{-1}(p))$, and calls it for $p = 1/2$ the median interval;
the characterization of medians, the closed interval and the proofs are derived here. -/
theorem median_set_eq_Icc (hA : mA ≤ N) (hB : mB ≤ N) {x : ℕ} (hLx : mA + mB - N < x)
    (hxU : x < min mA mB) :
    ∃ a b : ℝ, a < b ∧
      ∑ k ∈ range x, extHypergeom N mA mB a k = 1 / 2 ∧
      (∀ a', ∑ k ∈ range x, extHypergeom N mA mB a' k = 1 / 2 → a' = a) ∧
      ∑ k ∈ range (x + 1), extHypergeom N mA mB b k = 1 / 2 ∧
      (∀ b', ∑ k ∈ range (x + 1), extHypergeom N mA mB b' k = 1 / 2 → b' = b) ∧
      (∀ α, (1 / 2 ≤ ∑ k ∈ range (x + 1), extHypergeom N mA mB α k ∧
          1 / 2 ≤ ∑ k ∈ Icc x (min mA mB), extHypergeom N mA mB α k) ↔
        (1 / 2 ≤ ∑ k ∈ range (x + 1), extHypergeom N mA mB α k ∧
          ∑ k ∈ range x, extHypergeom N mA mB α k ≤ 1 / 2)) ∧
      {α | 1 / 2 ≤ ∑ k ∈ range (x + 1), extHypergeom N mA mB α k ∧
          1 / 2 ≤ ∑ k ∈ Icc x (min mA mB), extHypergeom N mA mB α k} = Set.Icc a b ∧
      interior {α | 1 / 2 ≤ ∑ k ∈ range (x + 1), extHypergeom N mA mB α k ∧
          1 / 2 ≤ ∑ k ∈ Icc x (min mA mB), extHypergeom N mA mB α k} = Set.Ioo a b := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  have hLy : mA + mB - N ≤ y := by omega
  have hyU : y < min mA mB := by omega
  obtain ⟨a, ha, hau⟩ := existsUnique_cdf_eq hA hB hLy hyU (p := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨b, hb, hbu⟩ := existsUnique_cdf_eq hA hB (le_of_lt hLx) hxU (p := 1 / 2) (by norm_num)
    (by norm_num)
  have hy := cdf_strictAnti hA hLy hyU
  have hx := cdf_strictAnti hA (le_of_lt hLx) hxU
  have hiff : ∀ α, (1 / 2 ≤ ∑ k ∈ range (y + 1 + 1), extHypergeom N mA mB α k ∧
      1 / 2 ≤ ∑ k ∈ Icc (y + 1) (min mA mB), extHypergeom N mA mB α k) ↔
      (1 / 2 ≤ ∑ k ∈ range (y + 1 + 1), extHypergeom N mA mB α k ∧
        ∑ k ∈ range (y + 1), extHypergeom N mA mB α k ≤ 1 / 2) := by
    intro α
    have := sum_range_add_sum_Icc hA hB (y + 1) α
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hset : {α | 1 / 2 ≤ ∑ k ∈ range (y + 1 + 1), extHypergeom N mA mB α k ∧
      1 / 2 ≤ ∑ k ∈ Icc (y + 1) (min mA mB), extHypergeom N mA mB α k} = Set.Icc a b := by
    ext α
    have e1 : (∑ k ∈ range (y + 1), extHypergeom N mA mB α k ≤ 1 / 2) ↔ a ≤ α := by
      rw [← ha]; exact hy.le_iff_ge
    have e2 : (1 / 2 ≤ ∑ k ∈ range (y + 1 + 1), extHypergeom N mA mB α k) ↔ α ≤ b := by
      rw [← hb]; exact hx.le_iff_ge
    rw [Set.mem_ofPred_eq, hiff α, Set.mem_Icc, e1, e2, and_comm]
  have hab : a < b := by
    have hpos : 0 < extHypergeom N mA mB b (y + 1) := by
      rw [extHypergeom, ite_eq_left (mem_Icc.2 ⟨le_of_lt hLx, le_of_lt hxU⟩)]
      exact div_pos (mul_pos (weight_pos hA (mem_Icc.2 ⟨le_of_lt hLx, le_of_lt hxU⟩))
        (exp_pos _)) (denom_pos hA hB b)
    have h1 : ∑ k ∈ range (y + 1), extHypergeom N mA mB b k < 1 / 2 := by
      rw [← hb, Finset.sum_range_succ _ (y + 1)]
      linarith
    rw [← ha] at h1
    exact hy.lt_iff_gt.1 h1
  refine ⟨a, b, hab, ha, hau, hb, hbu, hiff, hset, ?_⟩
  rw [hset, interior_Icc]

/-- **At the extreme counts the likelihood has no maximum.** Let $m_A, m_B \le N$, with
$L = \max(m_A + m_B - N, 0) < U = \min(m_A, m_B)$, and for a real $a$ and a natural number $k$ let
$P_a(X = k)$ be the extended hypergeometric probability
$\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{ka} / \sum_{j=L}^{U}\binom{m_A}{j}\binom{N-m_A}{m_B-j}e^{ja}$
of $k$ for $L \le k \le U$, and $0$ for other $k$. Then:

- $a \mapsto P_a(X = L)$ is strictly decreasing and tends to $1$ as $a \to -\infty$;
- $a \mapsto P_a(X = U)$ is strictly increasing and tends to $1$ as $a \to \infty$.

Source: K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric
of affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS
ONE 20(1) (2025), e0316650, section "Special handling of the most extreme co-occurrences", which
states that at the counts $L$ and $U$ the extended-real-valued maximiser of (2) is $-\infty$ and
$+\infty$; the proof is derived here. -/
theorem likelihood_extremes (hA : mA ≤ N) (hB : mB ≤ N) (hLU : mA + mB - N < min mA mB) :
    StrictAnti (fun α => extHypergeom N mA mB α (mA + mB - N)) ∧
      Tendsto (fun α => extHypergeom N mA mB α (mA + mB - N)) atBot (𝓝 1) ∧
      StrictMono (fun α => extHypergeom N mA mB α (min mA mB)) ∧
      Tendsto (fun α => extHypergeom N mA mB α (min mA mB)) atTop (𝓝 1) := by
  set L := mA + mB - N
  set U := min mA mB
  have hL : ∀ α, extHypergeom N mA mB α L = ∑ k ∈ range (L + 1), extHypergeom N mA mB α k := by
    intro α
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => extHypergeom_eq_zero (by
      rw [mem_range] at hk; rw [mem_Icc]; omega), zero_add]
  have hU : ∀ α, extHypergeom N mA mB α U =
      1 - ∑ k ∈ range (U - 1 + 1), extHypergeom N mA mB α k := by
    intro α
    have := sum_range_add_sum_Icc hA hB U α
    rw [Finset.Icc_self, sum_singleton] at this
    rw [Nat.sub_add_cancel (by omega : 1 ≤ U)]
    linarith
  have hLL : L ≤ L := le_rfl
  have hU1 : L ≤ U - 1 := by omega
  have hU1' : U - 1 < U := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α β h
    simp only [hL]
    exact cdf_strictAnti hA hLL hLU h
  · simp only [hL]
    exact cdf_tendsto_atBot hA hLL hB
  · intro α β h
    simp only [hU]
    have := cdf_strictAnti hA hU1 hU1' h
    simp only at this
    linarith
  · simp only [hU]
    have := (cdf_tendsto_atTop hA hB hU1').const_sub 1
    simpa using this

/-- **The test-inverted confidence interval.** Let $m_A, m_B \le N$, $L = \max(m_A + m_B - N, 0)$,
$U = \min(m_A, m_B)$ and $\gamma > 0$, and for a real $a$ and natural numbers $k$, $x$ let
$P_a(X = k)$ be the extended hypergeometric probability
$\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{ka} / \sum_{j=L}^{U}\binom{m_A}{j}\binom{N-m_A}{m_B-j}e^{ja}$
of $k$ for $L \le k \le U$ and $0$ for other $k$, $F(x, a) = \sum_{k \le x} P_a(X = k)$ and
$G(x, a) = \sum_{k=x}^{U} P_a(X = k)$. The equal-tailed test of level $\gamma$ of the parameter
value $a_0$ rejects $x$ when $F(x, a_0) \le \gamma/2$ or $G(x, a_0) \le \gamma/2$, and the
confidence set of $x$ is $C(x) = \{a : F(x, a) > \gamma/2,\ G(x, a) > \gamma/2\}$, the $a_0$ whose
test does not reject $x$. Then:

- for reals $a < b$ and $L \le x < y \le U$, $P_b(X = x)/P_a(X = x) < P_b(X = y)/P_a(X = y)$;
- for every real $a_0$, the set of the natural numbers $x$ with $F(x, a_0) \le \gamma/2$ contains,
  with each of its elements $x$, every natural number $y \le x$, and the set of the $x$ with
  $G(x, a_0) \le \gamma/2$ contains, with each of its elements $x$, every natural number $y \ge x$;
- for every natural number $x$, $C(x)$ contains every real between two of its elements;
- for every real $a$, $\sum_{x \in \{L, \dots, U\},\ a \in C(x)} P_a(X = x) \ge 1 - \gamma$.

Source: K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric
of affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS
ONE 20(1) (2025), e0316650, section "Advances: Four types of confidence intervals", (4), which
states, for this family, the monotone likelihood ratio, that the equal-tailed test rejects for
$X \le k_1$ or $X \ge k_2$, that the inverted confidence set is an interval and that its probability
of covering the parameter is at least $1 - \gamma$; the proofs are derived here. -/
theorem testInverted_interval (hA : mA ≤ N) (hB : mB ≤ N) {γ : ℝ} (hγ : 0 < γ) :
    (∀ α β : ℝ, α < β → ∀ x ∈ Icc (mA + mB - N) (min mA mB), ∀ y ∈ Icc (mA + mB - N) (min mA mB),
      x < y → extHypergeom N mA mB β x / extHypergeom N mA mB α x <
        extHypergeom N mA mB β y / extHypergeom N mA mB α y) ∧
    (∀ α₀ : ℝ,
      IsLowerSet {x : ℕ | ∑ k ∈ range (x + 1), extHypergeom N mA mB α₀ k ≤ γ / 2} ∧
      IsUpperSet {x : ℕ | ∑ k ∈ Icc x (min mA mB), extHypergeom N mA mB α₀ k ≤ γ / 2}) ∧
    (∀ x : ℕ, Set.OrdConnected {α | γ / 2 < ∑ k ∈ range (x + 1), extHypergeom N mA mB α k ∧
      γ / 2 < ∑ k ∈ Icc x (min mA mB), extHypergeom N mA mB α k}) ∧
    (∀ α : ℝ, 1 - γ ≤ ∑ x ∈ (Icc (mA + mB - N) (min mA mB)).filter (fun x =>
      γ / 2 < ∑ k ∈ range (x + 1), extHypergeom N mA mB α k ∧
        γ / 2 < ∑ k ∈ Icc x (min mA mB), extHypergeom N mA mB α k), extHypergeom N mA mB α x) := by
  set S := Icc (mA + mB - N) (min mA mB)
  have hnn : ∀ α k, 0 ≤ extHypergeom N mA mB α k := fun α k => extHypergeom_nonneg _ _ _ _ _
  refine ⟨fun α β hαβ x hx y hy hxy => ?_, fun α₀ => ⟨?_, ?_⟩, fun x => ?_, fun α => ?_⟩
  · -- monotone likelihood ratio
    set Dα := ∑ j ∈ S, (mA.choose j * (N - mA).choose (mB - j) : ℝ) * exp (j * α) with hDα
    set Dβ := ∑ j ∈ S, (mA.choose j * (N - mA).choose (mB - j) : ℝ) * exp (j * β) with hDβ
    have h1 : 0 < Dα := denom_pos hA hB α
    have h2 : 0 < Dβ := denom_pos hA hB β
    have hrat : ∀ z ∈ S, extHypergeom N mA mB β z / extHypergeom N mA mB α z =
        exp (z * (β - α)) * (Dα / Dβ) := by
      intro z hz
      have hw := weight_pos hA hz
      have hpα : extHypergeom N mA mB α z =
          (mA.choose z * (N - mA).choose (mB - z) : ℝ) * exp (z * α) / Dα := by
        rw [extHypergeom, ite_eq_left hz]
      have hpβ : extHypergeom N mA mB β z =
          (mA.choose z * (N - mA).choose (mB - z) : ℝ) * exp (z * β) / Dβ := by
        rw [extHypergeom, ite_eq_left hz]
      rw [hpα, hpβ, show (z : ℝ) * β = z * α + z * (β - α) by ring, exp_add]
      have := exp_pos ((z : ℝ) * α)
      field_simp
      exact div_self hw.ne'
    rw [hrat x hx, hrat y hy]
    refine mul_lt_mul_of_pos_right (exp_lt_exp.2 ?_) (div_pos h1 h2)
    have : (x : ℝ) < y := by exact_mod_cast hxy
    nlinarith
  · intro a b hba ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hnn α₀ k) ha
    exact range_subset_range.2 (by omega)
  · intro a b hab ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hnn α₀ k) ha
    exact Icc_subset_Icc_left hab
  · have h1 : IsLowerSet {α : ℝ | γ / 2 < ∑ k ∈ range (x + 1), extHypergeom N mA mB α k} :=
      fun a b hba ha => lt_of_lt_of_le ha (cdf_antitone hA hB x hba)
    have h2 : IsUpperSet {α : ℝ | γ / 2 < ∑ k ∈ Icc x (min mA mB), extHypergeom N mA mB α k} :=
      fun a b hab ha => lt_of_lt_of_le ha (upper_monotone hA hB x hab)
    exact h1.ordConnected.inter h2.ordConnected
  · -- coverage
    set F := fun x => ∑ k ∈ range (x + 1), extHypergeom N mA mB α k
    set G := fun x => ∑ k ∈ Icc x (min mA mB), extHypergeom N mA mB α k
    set T₁ := S.filter fun x => F x ≤ γ / 2
    set T₂ := S.filter fun x => G x ≤ γ / 2
    have hT₁ : ∑ x ∈ T₁, extHypergeom N mA mB α x ≤ γ / 2 := by
      rcases T₁.eq_empty_or_nonempty with h | h
      · rw [h, sum_empty]; linarith
      · have hm := T₁.max'_mem h
        have hsub : T₁ ⊆ range (T₁.max' h + 1) := fun z hz =>
          mem_range.2 (Nat.lt_succ_of_le (T₁.le_max' z hz))
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hnn α k) ?_
        exact (mem_filter.1 hm).2
    have hT₂ : ∑ x ∈ T₂, extHypergeom N mA mB α x ≤ γ / 2 := by
      rcases T₂.eq_empty_or_nonempty with h | h
      · rw [h, sum_empty]; linarith
      · have hm := T₂.min'_mem h
        have hsub : T₂ ⊆ Icc (T₂.min' h) (min mA mB) := fun z hz =>
          mem_Icc.2 ⟨T₂.min'_le z hz, (mem_Icc.1 (mem_filter.1 hz).1).2⟩
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hnn α k) ?_
        exact (mem_filter.1 hm).2
    have htot := sum_extHypergeom hA hB α
    have hsplit := Finset.sum_filter_add_sum_filter_not S
      (fun x => γ / 2 < F x ∧ γ / 2 < G x) (fun x => extHypergeom N mA mB α x)
    have hsub : S.filter (fun x => ¬ (γ / 2 < F x ∧ γ / 2 < G x)) ⊆ T₁ ∪ T₂ := by
      intro z hz
      rw [mem_filter, not_and_or, not_lt, not_lt] at hz
      rcases hz.2 with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨hz.1, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hz.1, h⟩)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hnn α k
    have hunion := Finset.sum_union_inter (s₁ := T₁) (s₂ := T₂)
      (f := fun x => extHypergeom N mA mB α x)
    have hinter : 0 ≤ ∑ x ∈ T₁ ∩ T₂, extHypergeom N mA mB α x :=
      Finset.sum_nonneg fun k _ => hnn α k
    change ∑ x ∈ S.filter (fun x => γ / 2 < F x ∧ γ / 2 < G x), extHypergeom N mA mB α x +
      ∑ x ∈ S.filter (fun x => ¬ (γ / 2 < F x ∧ γ / 2 < G x)), extHypergeom N mA mB α x =
        ∑ x ∈ S, extHypergeom N mA mB α x at hsplit
    change 1 - γ ≤ ∑ x ∈ S.filter (fun x => γ / 2 < F x ∧ γ / 2 < G x), extHypergeom N mA mB α x
    linarith

end Results

end Domains.Biology.Ecology.CooccurrenceAffinity
