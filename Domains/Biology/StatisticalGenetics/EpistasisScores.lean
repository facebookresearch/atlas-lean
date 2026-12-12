/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.BDeuPurity
public import MathlibExt.MeasureTheory.Measure.PiWithDensity
public import MathlibExt.Probability.Distributions.DirichletMultinomialMarginal
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# K2, Gini and G scores of a k-locus genotype model

In a case–control or multi-state association study, $L$ individuals are classified by the joint
genotype $i$ of a candidate set of SNPs (for $k$ SNPs coded $0, 1, 2$, one of the $I = 3^k$
genotype combinations) and by their phenotype state $j$, one of $J$ states ($J = 2$ for
case–control). Writing $n_{ij}$ for the number of individuals with combination $i$ and state $j$
and $n_i = \sum_j n_{ij}$, Tuo et al. screen candidate SNP sets with two scores of this table,
the K2 score, which they take from Cooper and Herskovits, and a Gini score, and test the
shortlisted sets with a G statistic. This module defines the Gini score and the G statistic and
proves their basic properties, and identifies the K2 score with the Bayesian Dirichlet equivalent
uniform (BDeu) local score of `WantedExt.Biology.BDeuPurityWanted.bdeuLocalScore` and with a
marginal likelihood under uniform Dirichlet priors; the K2 score gets no definition of its own.

## Main definitions

* `giniScore n`: the Gini score $\sum_i P_i (1 - \sum_j p_{ij}^2)$, with $P_i = n_i/L$ and
  $p_{ij} = n_{ij}/n_i$.
* `gScore n E`: the G statistic $2 \sum_{i,j} n_{ij} \ln(n_{ij}/E_{ij})$ for expected numbers
  $E_{ij}$, the cells with $n_{ij} = 0$ adding $0$.

## Main results

* `giniScore_mem_Icc`: $0 \le \mathrm{Gini} \le 1 - 1/J$.
* `giniScore_eq_zero_iff`: $\mathrm{Gini} = 0$ exactly when the individuals of each genotype
  combination all have one phenotype state.
* `gScore_nonneg`, `gScore_eq_zero_iff`: for nonnegative expected numbers with the observed total,
  positive wherever a count is, $G \ge 0$, with equality exactly when every $E_{ij} = n_{ij}$.
* `bdeuLocalScore_eq_prod_factorial`: for $J = m + 1$ states and $I$ combinations, the K2 score
  $\prod_i (J-1)!/(n_i + J - 1)! \prod_j n_{ij}!$ is the BDeu local score with prior equivalent
  sample size $IJ$, and the product over $i$ of the Dirichlet–multinomial marginal likelihoods
  with all parameters $1$.
* `lintegral_prod_pow_pi_dirichletMeasure`: the K2 score is the integral of the likelihood
  $\prod_{i,j} \theta_{ij}^{n_{ij}}$ against independent Dirichlet distributions with all
  parameters $1$ on the phenotype probabilities $\theta_i$ of the combinations.

## Implementation notes

Genotype combinations and phenotype states range over arbitrary finite types; the $3^k$ joint
genotypes of $k$ SNPs are one instance. Counts are natural numbers and expected numbers real
numbers. A quotient by $0$ is $0$ and the logarithm of a real $x$ is $\ln|x|$, with $\ln 0 = 0$:
in the Gini score a combination with $n_i = 0$ adds $0$, and in the G statistic a cell with
$n_{ij} = 0$ adds $0$, which is the source's omission of such cells, and so does a cell with
$n_{ij} > 0$ and $E_{ij} = 0$, which the theorems about $G$ exclude by hypothesis. The K2 theorems
take $J = m + 1 \ge 1$ states, as the Dirichlet distribution is defined on vectors with at least one
coordinate.

Not formalized: the ranking of candidate models by $\log \mathrm{K2}$ and by the Gini score, the
expected numbers $E_{ij}$, which the source obtains from the Hardy–Weinberg principle, the
reference $\chi^2$ distribution of $G$ with its degrees of freedom $(I-1)(J-1)$ and their reduction
for sparse classes, and the Bonferroni level of the test.

## References

* S. Tuo, J. Zhang, X. Yuan, Y. Zhang and Z. Liu, "FHSA-SED: two-locus model detection for
  genome-wide association study with harmony search algorithm", PLoS ONE 11(3) (2016), e0150669,
  <https://doi.org/10.1371/journal.pone.0150669>, read in its published open-access version
  (PMC4807955): Methods, Eq (1) (the K2 score), Eq (2) (the Gini score) and Eqs (5)–(7) (the
  G statistic).
* G. F. Cooper and E. Herskovits, "A Bayesian method for the induction of probabilistic networks
  from data", Machine Learning 9 (1992), 309–347 (not read).
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.StatisticalGenetics.EpistasisScores

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Nat
open WantedExt.Biology.BDeuPurityWanted (bdeuLocalScore)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Gini score of a genotype–phenotype table.** Let the individuals of a sample be classified by
their genotype combination $i$, in a finite set (for $k$ SNPs coded $0, 1, 2$, the $I = 3^k$ joint
genotypes), and by their phenotype state $j$, in a finite set of $J$ states ($J = 2$ for
case–control). Let $n_{ij}$ be the number of individuals with combination $i$ and state $j$,
$n_i = \sum_j n_{ij}$ and $L = \sum_i n_i$. With $P_i = n_i/L$ and $p_{ij} = n_{ij}/n_i$, the Gini
score is

$$\mathrm{Gini} = \sum_i P_i \Bigl(1 - \sum_j p_{ij}^2\Bigr),$$

the weighted Gini impurity of the partition of the individuals by genotype combination. Here a
quotient by $0$ is $0$: a combination with $n_i = 0$ adds $0$, and the score is $0$ when $L = 0$.

Source: introduced here, for the Gini-score of S. Tuo, J. Zhang, X. Yuan, Y. Zhang and Z. Liu,
"FHSA-SED: two-locus model detection for genome-wide association study with harmony search
algorithm", PLoS ONE 11(3) (2016), e0150669, Methods, Eq (2), where $p_{ij} = n_{ij}/n_i$ and
$P_i = n_i/L$ are given for a $k$-locus combination model. -/
noncomputable def giniScore (n : ι → κ → ℕ) : ℝ :=
  ∑ i, (∑ j, (n i j : ℝ)) / (∑ i', ∑ j, (n i' j : ℝ)) *
    (1 - ∑ j, ((n i j : ℝ) / ∑ j', (n i j' : ℝ)) ^ 2)

/-- **G statistic of a genotype–phenotype table.** Let $n_{ij}$ be the observed numbers of
individuals with genotype combination $i$ and phenotype state $j$, for $i$ and $j$ in finite sets,
and let $E_{ij}$ be real numbers, the expected numbers under a null hypothesis. The G statistic is

$$G = 2 \sum_{i,j} n_{ij} \ln\frac{n_{ij}}{E_{ij}},$$

where the cells with $n_{ij} = 0$ add $0$. A quotient by $0$ is $0$ and the logarithm of a real $x$
is $\ln|x|$, with $\ln 0 = 0$, so a cell with $n_{ij} > 0$ and $E_{ij} = 0$ also adds $0$.

Source: introduced here, for the G-test statistic of S. Tuo, J. Zhang, X. Yuan, Y. Zhang and Z. Liu,
"FHSA-SED: two-locus model detection for genome-wide association study with harmony search
algorithm", PLoS ONE 11(3) (2016), e0150669, Methods, Eqs (6) and (7), with observed numbers
$O_{ij}$ and expected numbers $E_{ij}$, Eq (7) omitting the cells with $O_{ij} = 0$. -/
noncomputable def gScore (n : ι → κ → ℕ) (E : ι → κ → ℝ) : ℝ :=
  2 * ∑ i, ∑ j, (n i j : ℝ) * Real.log (n i j / E i j)

/-- For nonnegative reals $x_j$ with positive sum $s$, the squares of $p_j = x_j / s$ satisfy
$1/J \le \sum_j p_j^2 \le 1$, with $\sum_j p_j^2 = 1$ exactly when at most one $x_j$ is
nonzero. -/
private theorem sum_sq_div_bounds {x : κ → ℝ} (hx : ∀ j, 0 ≤ x j) (hs : 0 < ∑ j, x j) :
    1 / (Fintype.card κ : ℝ) ≤ ∑ j, (x j / ∑ j', x j') ^ 2 ∧
      ∑ j, (x j / ∑ j', x j') ^ 2 ≤ 1 ∧
      (∑ j, (x j / ∑ j', x j') ^ 2 = 1 ↔ ∀ j j', x j ≠ 0 → x j' ≠ 0 → j = j') := by
  classical
  set s := ∑ j', x j' with hsdef
  have hp0 : ∀ j, 0 ≤ x j / s := fun j => div_nonneg (hx j) hs.le
  have hsum1 : ∑ j, x j / s = 1 := by rw [← Finset.sum_div]; exact div_self hs.ne'
  have hp1 : ∀ j, x j / s ≤ 1 := fun j => by
    rw [← hsum1]; exact Finset.single_le_sum (fun j _ => hp0 j) (Finset.mem_univ j)
  have hsq_le : ∀ j, (x j / s) ^ 2 ≤ x j / s := fun j => by nlinarith [hp0 j, hp1 j]
  refine ⟨?_, ?_, ?_⟩
  · have hne : Nonempty κ := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp [hsdef] at hs
    have hJ : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset κ)) (f := fun j => x j / s)
    rw [hsum1, Finset.card_univ] at h
    rw [div_le_iff₀ hJ]
    nlinarith
  · calc ∑ j, (x j / s) ^ 2 ≤ ∑ j, x j / s := Finset.sum_le_sum fun j _ => hsq_le j
      _ = 1 := hsum1
  · constructor
    · intro h j j' hj hj'
      by_contra hne
      have hzero : ∑ j, (x j / s - (x j / s) ^ 2) = 0 := by
        rw [Finset.sum_sub_distrib, hsum1, h, sub_self]
      have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sub_nonneg.mpr (hsq_le j))).1 hzero
      have hone : ∀ k, x k ≠ 0 → x k / s = 1 := fun k hk => by
        have hpos : 0 < x k / s := div_pos (lt_of_le_of_ne (hx k) (Ne.symm hk)) hs
        have := hall k (Finset.mem_univ k)
        have h2 : x k / s * (1 - x k / s) = 0 := by linarith
        rcases mul_eq_zero.1 h2 with h3 | h3
        · exact absurd h3 hpos.ne'
        · linarith
      have hpair : x j / s + x j' / s ≤ ∑ k, x k / s := by
        rw [← Finset.sum_pair (f := fun k => x k / s) hne]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hp0 k
      rw [hone j hj, hone j' hj', hsum1] at hpair
      linarith
    · intro hpure
      obtain ⟨j₀, hj₀⟩ : ∃ j₀, x j₀ ≠ 0 := by
        by_contra h
        push Not at h
        simp [hsdef, h] at hs
      have hrest : ∀ k, k ≠ j₀ → x k = 0 := fun k hk => by
        by_contra h
        exact hk (hpure k j₀ h hj₀)
      have hs₀ : s = x j₀ := by
        rw [hsdef]
        exact Finset.sum_eq_single j₀ (fun k _ hk => hrest k hk) (by simp)
      rw [Finset.sum_eq_single j₀ (fun k _ hk => by rw [hrest k hk, zero_div]; ring) (by simp),
        hs₀, div_self hj₀, one_pow]

/-- Each term of the Gini score is nonnegative and at most $P_i (1 - 1/J)$. -/
private theorem giniTerm_bounds (n : ι → κ → ℕ) (i : ι) :
    0 ≤ (∑ j, (n i j : ℝ)) / (∑ i', ∑ j, (n i' j : ℝ)) *
        (1 - ∑ j, ((n i j : ℝ) / ∑ j', (n i j' : ℝ)) ^ 2) ∧
      (∑ j, (n i j : ℝ)) / (∑ i', ∑ j, (n i' j : ℝ)) *
          (1 - ∑ j, ((n i j : ℝ) / ∑ j', (n i j' : ℝ)) ^ 2) ≤
        (∑ j, (n i j : ℝ)) / (∑ i', ∑ j, (n i' j : ℝ)) * (1 - 1 / (Fintype.card κ : ℝ)) := by
  have hPi : 0 ≤ (∑ j, (n i j : ℝ)) / (∑ i', ∑ j, (n i' j : ℝ)) := by positivity
  rcases (Finset.sum_nonneg fun j _ => (Nat.cast_nonneg (n i j) : (0 : ℝ) ≤ n i j)).eq_or_lt
    with h | h
  · rw [← h, zero_div, zero_mul, zero_mul]
    exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨h1, h2, -⟩ := sum_sq_div_bounds (fun j => (Nat.cast_nonneg (n i j) : (0 : ℝ) ≤ n i j)) h
    exact ⟨mul_nonneg hPi (by linarith), mul_le_mul_of_nonneg_left (by linarith) hPi⟩

/-- **The Gini score lies between $0$ and $1 - 1/J$.** Let $n_{ij}$ be the number of individuals
with genotype combination $i$, in a finite set, and phenotype state $j$, in a finite set of $J$
states, $n_i = \sum_j n_{ij}$ and $L = \sum_i n_i$. Then the Gini score
$\mathrm{Gini} = \sum_i P_i (1 - \sum_j p_{ij}^2)$, with $P_i = n_i/L$, $p_{ij} = n_{ij}/n_i$ and a
quotient by $0$ read as $0$, satisfies

$$0 \le \mathrm{Gini} \le 1 - \frac{1}{J}.$$

Here $1/J$ is read as $0$ when $J = 0$, where there are no individuals and the score is $0$. For
$J = 1$ the bound gives $\mathrm{Gini} = 0$.

Source: derived here, for the Gini-score of S. Tuo, J. Zhang, X. Yuan, Y. Zhang and Z. Liu,
"FHSA-SED: two-locus model detection for genome-wide association study with harmony search
algorithm", PLoS ONE 11(3) (2016), e0150669, Methods, Eq (2). -/
theorem giniScore_mem_Icc (n : ι → κ → ℕ) :
    0 ≤ giniScore n ∧ giniScore n ≤ 1 - 1 / (Fintype.card κ : ℝ) := by
  have hJ : 0 ≤ 1 - 1 / (Fintype.card κ : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card κ) with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h
      rw [sub_nonneg, div_le_one (by linarith)]
      exact this
  have hsumP : ∑ i, (∑ j, (n i j : ℝ)) / (∑ i', ∑ j, (n i' j : ℝ)) ≤ 1 := by
    rw [← Finset.sum_div]
    rcases (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      (Nat.cast_nonneg (n i j) : (0 : ℝ) ≤ n i j)).eq_or_lt with h | h
    · rw [← h, div_zero]
      exact zero_le_one
    · rw [div_self h.ne']
  unfold giniScore
  constructor
  · exact Finset.sum_nonneg fun i _ => (giniTerm_bounds n i).1
  · calc _ ≤ ∑ i, (∑ j, (n i j : ℝ)) / (∑ i', ∑ j, (n i' j : ℝ)) *
            (1 - 1 / (Fintype.card κ : ℝ)) := Finset.sum_le_sum fun i _ => (giniTerm_bounds n i).2
      _ = (∑ i, (∑ j, (n i j : ℝ)) / (∑ i', ∑ j, (n i' j : ℝ))) *
            (1 - 1 / (Fintype.card κ : ℝ)) := by rw [Finset.sum_mul]
      _ ≤ 1 * (1 - 1 / (Fintype.card κ : ℝ)) := mul_le_mul_of_nonneg_right hsumP hJ
      _ = 1 - 1 / (Fintype.card κ : ℝ) := one_mul _

/-- **The Gini score vanishes exactly on pure tables.** Let $n_{ij}$ be the number of individuals
with genotype combination $i$, in a finite set, and phenotype state $j$, in a finite set of $J$
states, $n_i = \sum_j n_{ij}$ and $L = \sum_i n_i$. Then the Gini score
$\mathrm{Gini} = \sum_i P_i (1 - \sum_j p_{ij}^2)$, with $P_i = n_i/L$, $p_{ij} = n_{ij}/n_i$ and a
quotient by $0$ read as $0$, is $0$ if and only if every genotype combination is pure:
$n_{ij} \ne 0$ and $n_{ij'} \ne 0$ imply $j = j'$, so the individuals of each combination all have
one phenotype state.

Source: derived here, for the Gini-score of S. Tuo, J. Zhang, X. Yuan, Y. Zhang and Z. Liu,
"FHSA-SED: two-locus model detection for genome-wide association study with harmony search
algorithm", PLoS ONE 11(3) (2016), e0150669, Methods, Eq (2), which the source uses to measure the
impurity of a data partition. -/
theorem giniScore_eq_zero_iff (n : ι → κ → ℕ) :
    giniScore n = 0 ↔ ∀ i j j', n i j ≠ 0 → n i j' ≠ 0 → j = j' := by
  unfold giniScore
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => (giniTerm_bounds n i).1]
  constructor
  · intro h i j j' hj hj'
    have hrow : 0 < ∑ j, (n i j : ℝ) :=
      lt_of_lt_of_le (by exact_mod_cast Nat.pos_of_ne_zero hj)
        (Finset.single_le_sum (fun j _ => (Nat.cast_nonneg (n i j) : (0 : ℝ) ≤ n i j))
          (Finset.mem_univ j))
    have hL : 0 < ∑ i', ∑ j, (n i' j : ℝ) :=
      lt_of_lt_of_le hrow (Finset.single_le_sum (f := fun i' => ∑ j, (n i' j : ℝ))
        (fun i' _ => Finset.sum_nonneg fun j _ => Nat.cast_nonneg _) (Finset.mem_univ i))
    rcases mul_eq_zero.1 (h i (Finset.mem_univ i)) with h1 | h1
    · exact absurd h1 (div_pos hrow hL).ne'
    · have hb := sum_sq_div_bounds (fun j => (Nat.cast_nonneg (n i j) : (0 : ℝ) ≤ n i j)) hrow
      exact hb.2.2.1 (by linarith) j j' (by exact_mod_cast hj) (by exact_mod_cast hj')
  · intro hpure i _
    rcases (Finset.sum_nonneg fun j _ => (Nat.cast_nonneg (n i j) : (0 : ℝ) ≤ n i j)).eq_or_lt
      with h | h
    · rw [← h, zero_div, zero_mul]
    · have hb := sum_sq_div_bounds (fun j => (Nat.cast_nonneg (n i j) : (0 : ℝ) ≤ n i j)) h
      rw [hb.2.2.2 fun j j' hj hj' => hpure i j j' (by exact_mod_cast hj) (by exact_mod_cast hj'),
        sub_self, mul_zero]

/-- For $O \ge 0$, $E \ge 0$ with $E > 0$ when $O > 0$: $O - E \le O \ln(O/E)$, with equality
exactly when $E = O$. -/
private theorem cell_bound {O E : ℝ} (hO : 0 ≤ O) (hE : 0 ≤ E) (hpos : O ≠ 0 → 0 < E) :
    O - E ≤ O * Real.log (O / E) ∧ (O * Real.log (O / E) = O - E ↔ E = O) := by
  rcases hO.eq_or_lt with h | h
  · subst h
    refine ⟨by simp only [zero_mul, zero_sub, neg_nonpos]; exact hE, ?_⟩
    simp only [zero_mul, zero_sub]
    constructor
    · intro h0; linarith
    · intro h0; rw [h0, neg_zero]
  · have hE' := hpos h.ne'
    have hlog : Real.log (O / E) = -Real.log (E / O) := by rw [← Real.log_inv, inv_div]
    have hfac : O * (E / O - 1) = E - O := by field_simp
    have key := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hE' h)) h.le
    refine ⟨by rw [hlog]; linarith, ⟨fun heq => ?_, fun heq => ?_⟩⟩
    · by_contra hne
      have hne' : E / O ≠ 1 := fun h1 => hne (by field_simp at h1; linarith)
      have strict := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hE' h) hne') h
      rw [hlog] at heq
      linarith
    · rw [heq, div_self h.ne', Real.log_one, mul_zero, sub_self]

/-- **The G statistic is nonnegative.** Let $n_{ij}$ be natural numbers, the observed numbers of
individuals with genotype combination $i$ and phenotype state $j$, for $i$ and $j$ in finite sets,
and let $E_{ij}$ be real expected numbers with $E_{ij} \ge 0$, $E_{ij} > 0$ whenever $n_{ij} \ne 0$,
and the observed total, $\sum_{i,j} E_{ij} = \sum_{i,j} n_{ij}$. Then

$$G = 2 \sum_{i,j} n_{ij} \ln\frac{n_{ij}}{E_{ij}} \ge 0,$$

where the cells with $n_{ij} = 0$ add $0$.

Source: derived here, for the G-test statistic of S. Tuo, J. Zhang, X. Yuan, Y. Zhang and Z. Liu,
"FHSA-SED: two-locus model detection for genome-wide association study with harmony search
algorithm", PLoS ONE 11(3) (2016), e0150669, Methods, Eqs (6) and (7), a statistic of what the
source calls a likelihood-ratio test. -/
theorem gScore_nonneg {n : ι → κ → ℕ} {E : ι → κ → ℝ} (hE : ∀ i j, 0 ≤ E i j)
    (hpos : ∀ i j, n i j ≠ 0 → 0 < E i j)
    (hsum : ∑ i, ∑ j, E i j = ∑ i, ∑ j, (n i j : ℝ)) : 0 ≤ gScore n E := by
  unfold gScore
  have h2 : ∑ i, ∑ j, ((n i j : ℝ) - E i j) ≤ ∑ i, ∑ j, (n i j : ℝ) * Real.log (n i j / E i j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      (cell_bound (Nat.cast_nonneg _) (hE i j) fun h => hpos i j (by exact_mod_cast h)).1
  have h0 : ∑ i, ∑ j, ((n i j : ℝ) - E i j) = 0 := by
    simp only [Finset.sum_sub_distrib, hsum, sub_self]
  linarith

/-- **The G statistic vanishes exactly at the expected numbers.** Let $n_{ij}$ be natural numbers,
the observed numbers of individuals with genotype combination $i$ and phenotype state $j$, for $i$
and $j$ in finite sets, and let $E_{ij}$ be real expected numbers with $E_{ij} \ge 0$, $E_{ij} > 0$
whenever $n_{ij} \ne 0$, and the observed total, $\sum_{i,j} E_{ij} = \sum_{i,j} n_{ij}$. Then
$G = 2 \sum_{i,j} n_{ij} \ln(n_{ij}/E_{ij})$, where the cells with $n_{ij} = 0$ add $0$, is $0$ if
and only if $E_{ij} = n_{ij}$ for all $i$ and $j$.

Source: derived here, for the G-test statistic of S. Tuo, J. Zhang, X. Yuan, Y. Zhang and Z. Liu,
"FHSA-SED: two-locus model detection for genome-wide association study with harmony search
algorithm", PLoS ONE 11(3) (2016), e0150669, Methods, Eqs (6) and (7). -/
theorem gScore_eq_zero_iff {n : ι → κ → ℕ} {E : ι → κ → ℝ} (hE : ∀ i j, 0 ≤ E i j)
    (hpos : ∀ i j, n i j ≠ 0 → 0 < E i j)
    (hsum : ∑ i, ∑ j, E i j = ∑ i, ∑ j, (n i j : ℝ)) :
    gScore n E = 0 ↔ ∀ i j, E i j = n i j := by
  have hc := fun i j =>
    cell_bound (Nat.cast_nonneg (n i j)) (hE i j) fun h => hpos i j (by exact_mod_cast h)
  have h0 : ∑ i, ∑ j, ((n i j : ℝ) - E i j) = 0 := by
    simp only [Finset.sum_sub_distrib, hsum, sub_self]
  have hD : ∀ i j, 0 ≤ (n i j : ℝ) * Real.log (n i j / E i j) - ((n i j : ℝ) - E i j) :=
    fun i j => sub_nonneg.mpr (hc i j).1
  have hsplit : ∑ i, ∑ j, (n i j : ℝ) * Real.log (n i j / E i j) =
      ∑ i, ∑ j, ((n i j : ℝ) * Real.log (n i j / E i j) - ((n i j : ℝ) - E i j)) := by
    simp only [Finset.sum_sub_distrib] at h0 ⊢
    linarith
  unfold gScore
  constructor
  · intro h i j
    have hz : ∑ i, ∑ j, ((n i j : ℝ) * Real.log (n i j / E i j) - ((n i j : ℝ) - E i j)) = 0 := by
      linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      hD i j).1 hz i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hD i j).1 hi j (Finset.mem_univ j)
    exact (hc i j).2.1 (by linarith)
  · intro h
    rw [hsplit, Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      rw [(hc i j).2.2 (h i j), sub_self], mul_zero]

/-- The Dirichlet–multinomial marginal likelihood with all parameters $1$ on $m + 1$ categories
is $m!/(n + m)! \prod_j c_j!$, for counts $c$ with total $n$. -/
private theorem dirichletMarginal_one {m : ℕ} (c : Fin (m + 1) → ℕ) :
    dirichletMarginal (fun _ : Fin (m + 1) => (1 : ℝ)) c =
      (m ! : ℝ) / ((∑ j, c j) + m)! * ∏ j, ((c j)! : ℝ) := by
  unfold dirichletMarginal
  have h1 : Real.Gamma (∑ _j : Fin (m + 1), (1 : ℝ)) = m ! := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_succ, Real.Gamma_nat_eq_factorial]
  have h2 : Real.Gamma (∑ _j : Fin (m + 1), (1 : ℝ) + ∑ j, (c j : ℝ)) = ((∑ j, c j) + m)! := by
    rw [← Real.Gamma_nat_eq_factorial]
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    ring
  have h3 : ∀ j, Real.Gamma (1 + (c j : ℝ)) / Real.Gamma 1 = (c j)! := fun j => by
    rw [Real.Gamma_one, div_one, add_comm, Real.Gamma_nat_eq_factorial]
  rw [h1, h2]
  simp only [h3]

/-- **The K2 score is a BDeu score and a product of Dirichlet–multinomial marginal likelihoods.**
Let $n_{ij}$ be the number of individuals with genotype combination $i \in \{1, \dots, I\}$ and
phenotype state $j \in \{1, \dots, J\}$, where $J = m + 1 \ge 1$, and let $n_i = \sum_j n_{ij}$.
Then the K2 score

$$\mathrm{K2} = \prod_{i=1}^{I} \frac{(J-1)!}{(n_i + J - 1)!} \prod_{j=1}^{J} n_{ij}!$$

equals the Bayesian Dirichlet equivalent uniform (BDeu) local score with prior equivalent sample
size $\alpha = IJ$, row totals $n_i$ and counts $n_{ij}$,

$$\prod_{i=1}^{I} \frac{\Gamma(\alpha/I)}{\Gamma(\alpha/I + n_i)}
  \prod_{j=1}^{J} \frac{\Gamma(\alpha/(IJ) + n_{ij})}{\Gamma(\alpha/(IJ))},$$

and the product over $i$ of the Dirichlet–multinomial marginal likelihoods with all $J$ parameters
equal to $1$,

$$\prod_{i=1}^{I} \frac{\Gamma(J)}{\Gamma(J + n_i)}
  \prod_{j=1}^{J} \frac{\Gamma(1 + n_{ij})}{\Gamma(1)}.$$

Source: derived here, for the K2-Score of S. Tuo, J. Zhang, X. Yuan, Y. Zhang and Z. Liu, "FHSA-SED:
two-locus model detection for genome-wide association study with harmony search algorithm", PLoS ONE
11(3) (2016), e0150669, Methods, Eq (1). -/
theorem bdeuLocalScore_eq_prod_factorial {I m : ℕ} (n : Fin I → Fin (m + 1) → ℕ) :
    ∏ i, ((m ! : ℝ) / ((∑ j, n i j) + m)! * ∏ j, ((n i j)! : ℝ)) =
        bdeuLocalScore ((I * (m + 1) : ℕ) : ℝ) (fun i => ∑ j, n i j) n ∧
      ∏ i, ((m ! : ℝ) / ((∑ j, n i j) + m)! * ∏ j, ((n i j)! : ℝ)) =
        ∏ i, dirichletMarginal (fun _ : Fin (m + 1) => (1 : ℝ)) (n i) := by
  refine ⟨?_, by simp only [dirichletMarginal_one]⟩
  rcases Nat.eq_zero_or_pos I with hI | hI
  · subst hI
    simp [bdeuLocalScore]
  unfold bdeuLocalScore
  have hq : ((I * (m + 1) : ℕ) : ℝ) / (I : ℝ) = (m : ℝ) + 1 := by
    have : (I : ℝ) ≠ 0 := by exact_mod_cast hI.ne'
    push_cast
    field_simp
  have hrq : ((I * (m + 1) : ℕ) : ℝ) / (((m + 1) * I : ℕ) : ℝ) = 1 := by
    rw [mul_comm (m + 1)]
    exact div_self (by positivity)
  rw [hq, hrq]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : Real.Gamma ((m : ℝ) + 1) = m ! := Real.Gamma_nat_eq_factorial m
  have h2 : Real.Gamma ((m : ℝ) + 1 + ((∑ j, n i j : ℕ) : ℝ)) = ((∑ j, n i j) + m)! := by
    rw [← Real.Gamma_nat_eq_factorial]
    congr 1
    push_cast
    ring
  have h3 : ∀ j, Real.Gamma (1 + (n i j : ℝ)) / Real.Gamma 1 = (n i j)! := fun j => by
    rw [Real.Gamma_one, div_one, add_comm, Real.Gamma_nat_eq_factorial]
  rw [h1, h2]
  simp only [h3]

/-- **The K2 score is the marginal likelihood under uniform Dirichlet priors.** Let the genotype
combinations $i$ range over a finite set and the phenotype states $j$ over $J = m + 1 \ge 1$
states, let $n_{ij}$ be natural numbers and $n_i = \sum_j n_{ij}$. Draw, independently for each
combination $i$, a vector $\theta_i = (\theta_{ij})_j$ of phenotype probabilities from the Dirichlet
distribution with all $J$ parameters equal to $1$, the uniform distribution on the probability
simplex. Then the expected likelihood of the counts is the K2 score:

$$\int \prod_i \prod_j \theta_{ij}^{n_{ij}} \, d\theta
  = \prod_i \frac{(J-1)!}{(n_i + J - 1)!} \prod_j n_{ij}!,$$

the integral taken in $[0, \infty]$, with a negative $\theta_{ij}$ counted as $0$, with respect to
the product of these distributions.

Source: derived here, for the K2-Score of S. Tuo, J. Zhang, X. Yuan, Y. Zhang and Z. Liu, "FHSA-SED:
two-locus model detection for genome-wide association study with harmony search algorithm", PLoS ONE
11(3) (2016), e0150669, Methods, Eq (1), which the source gives according to Theorem 1 of G. F.
Cooper and E. Herskovits, "A Bayesian method for the induction of probabilistic networks from data",
Machine Learning 9 (1992), 309–347 (not read). -/
theorem lintegral_prod_pow_pi_dirichletMeasure {m : ℕ} (n : ι → Fin (m + 1) → ℕ) :
    ∫⁻ θ, ∏ i, ∏ j, ENNReal.ofReal (θ i j) ^ n i j
        ∂Measure.pi (fun _ : ι => dirichletMeasure (fun _ : Fin (m + 1) => (1 : ℝ))) =
      ENNReal.ofReal (∏ i, ((m ! : ℝ) / ((∑ j, n i j) + m)! * ∏ j, ((n i j)! : ℝ))) := by
  have h1 : ∀ j : Fin (m + 1), (0 : ℝ) < (fun _ : Fin (m + 1) => (1 : ℝ)) j := fun _ => one_pos
  have := isProbabilityMeasure_dirichletMeasure h1
  have hg : ∀ i, Measurable fun t : Fin (m + 1) → ℝ => ∏ j, ENNReal.ofReal (t j) ^ n i j :=
    fun i => Finset.measurable_prod _ fun j _ =>
      (ENNReal.measurable_ofReal.comp (measurable_pi_apply j)).pow_const _
  refine (lintegral_fintype_prod_eq_prod
    (μ := fun _ : ι => dirichletMeasure (fun _ : Fin (m + 1) => (1 : ℝ))) hg).trans ?_
  simp only [lintegral_prod_pow_dirichletMeasure h1, dirichletMarginal_one]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity]

end Domains.Biology.StatisticalGenetics.EpistasisScores
