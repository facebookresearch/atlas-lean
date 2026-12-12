/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.LDScoreInflation
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Data.Matrix.Mul

/-!
# Effective number of independently associated SNPs

O'Connor et al. (2019) measure the polygenicity of a trait by the effective number of
independently associated SNPs $M_e = 3M/\kappa_e$, where $M$ is the number of SNPs, $\beta$ is
the vector of causal effects in standardized units, $R$ is the LD matrix, $\alpha = R\beta$ is
the vector of marginal effects and
$\kappa_e = (3\,\mathbb E(\alpha^2\beta^2) - 2\,\mathbb E(\beta^4))/\mathbb E(\alpha\beta)^2$,
with $\mathbb E$ the average over a uniformly random SNP of the expectation over the effects.
Without LD, $R = I$, this is $3M/\kappa$ with $\kappa = \mathbb E(\beta^4)/\mathbb E(\beta^2)^2$
the kurtosis of the effect of a random SNP.

In the source's random-effects model the effects are independent and normal,
$\beta_i \sim \mathcal N(0, \sigma_i^2)$. Then $M_e$ is the heritability
$h^2 = \sum_i \sigma_i^2$ divided by the average unit of heritability
$\mathbb E_{h^2}(\alpha^2) = h^{-2} \sum_i \sigma_i^2\, \mathbb E(\alpha_i^2)$, so that
$M_e = (\sum_i \sigma_i^2)^2 / \sum_i \sigma_i^2 \sum_j R_{ij}^2 \sigma_j^2$. This bounds the
share of heritability at SNPs with large marginal effects, and when all the effects have one
variance, $M_e$ is the number of SNPs divided by the mean LD score.

## Main definitions

* `effectiveNumber P R`: the effective number $M_e = 3M/\kappa_e$ of independently associated
  SNPs, for a measure `P` on `Fin M → ℝ` (the law of the effects) and a matrix `R` (the LD
  matrix).

## Main results

* `effectiveNumber_one`: with `R = 1`, $M_e = 3M/\kappa$ with
  $\kappa = \mathbb E(\beta^4)/\mathbb E(\beta^2)^2$.
* `effectiveNumber_pi`: for independent effects with mean $0$, second moments $\sigma_i^2$ and
  fourth moments $3\sigma_i^4$, and `R` with unit diagonal, $M\,\mathbb E(\alpha\beta)$ is
  $\sum_i \sigma_i^2$, $\mathbb E(\alpha_i^2) = \sum_j R_{ij}^2 \sigma_j^2$, and
  $M_e = h^2/\mathbb E_{h^2}(\alpha^2) =
  (\sum_i \sigma_i^2)^2 / \sum_i \sigma_i^2 \sum_j R_{ij}^2 \sigma_j^2$.
* `effectiveNumber_pi_one`: in the same model with `R = 1`,
  $M_e = (\sum_i \sigma_i^2)^2/\sum_i \sigma_i^4 = h^2/\mathbb E_{h^2}(\sigma^2)$, and $M_e = M$
  when all the $\sigma_i^2$ are equal and nonzero.
* `heritabilityFraction_le`: in the same model, for $T > 0$, the heritability-weighted
  probability that $\alpha^2 > T$ is at most $\mathbb E_{h^2}(\alpha^2)/T = h^2/(M_e T)$.
* `effectiveNumber_pi_ldCorr`: for a standardized genotype matrix `X`, the LD matrix of
  `ldCorr X`, and effects with one nonzero variance, $M_e$ is `M / meanLDScore X`.
* `effectiveNumber_pi_ldCorr_two`: for two uncorrelated SNPs with variances $c$ and $4c$,
  $M_e = 25/17$, while `2 / meanLDScore X = 2`.

## Implementation notes

* The law of the effects is any measure `P` on `Fin M → ℝ`, and the expectations are Bochner
  integrals against it, so the integral of a function that is not integrable is $0$; a quotient
  with denominator $0$ is $0$. The LD matrix is any real matrix.
* The random-effects model is the product `Measure.pi ν` of probability measures `ν i` on `ℝ`
  with finite fourth moments, mean $0$, second moment `s i` and fourth moment `3 * s i ^ 2`.
  Normal laws $\mathcal N(0, \sigma_i^2)$ satisfy these hypotheses, and the proofs use nothing
  else about them. The LD matrix has unit diagonal, as the source's derivation (Equation A23)
  assumes.
* Not formalized: that $M_e$ is close to the number of large-effect SNPs when a few of them
  explain most of the heritability (an approximation), and the polygenic prediction accuracy of
  the source's Equations A8, A9 and A28–A31, which needs normal posterior means.

## References

* L. J. O'Connor, A. P. Schoech, F. Hormozdiari, S. Gazal, N. Patterson and A. L. Price,
  *Extreme polygenicity of complex traits is explained by negative selection*, The American
  Journal of Human Genetics 105(3) (2019), 456–476, https://doi.org/10.1016/j.ajhg.2019.07.003,
  read in its copy on PubMed Central (PMC6732528): Material and Methods, Equation 1, and
  Appendix A, Equations A1–A10 and A21–A26.
-/

@[expose] public section

open MeasureTheory Matrix MathlibExt.Biology.StatisticalGenetics.LDScore
  MathlibExt.Biology.StatisticalGenetics.LDScoreInflation

namespace Domains.Biology.StatisticalGenetics.EffectivePolygenicity

variable {M : ℕ}

/-- **Effective number of independently associated SNPs.** Let $M$ be a number of SNPs, $R$ a
real $M \times M$ matrix (in the model, the LD matrix) and $P$ a measure on $\mathbb R^M$ (in the
model, the law of the vector $\beta$ of causal effects in standardized units, a probability
measure), and let $\alpha = R\beta$ be the vector of marginal effects. Write $\mathbb E$ for the
average over a uniformly random SNP $i$ of the integral against $P$, so that
$\mathbb E(\alpha\beta) = \frac1M \sum_{i=1}^M \int \alpha_i \beta_i \, dP(\beta)$, and likewise
for $\mathbb E(\alpha^2\beta^2)$ and $\mathbb E(\beta^4)$. The effective number of
independently associated SNPs is

$$M_e = \frac{3M}{\kappa_e}, \qquad
\kappa_e = \frac{3\,\mathbb E(\alpha^2\beta^2) - 2\,\mathbb E(\beta^4)}{\mathbb E(\alpha\beta)^2}.$$

A quotient with denominator $0$ is taken to be $0$, and so is the integral of a function that
is not integrable against $P$; thus $M_e = 0$ when $M = 0$, when $\mathbb E(\alpha\beta) = 0$ and
when $3\,\mathbb E(\alpha^2\beta^2) = 2\,\mathbb E(\beta^4)$.

Source: introduced here, for the effective number of independently associated SNPs of
L. J. O'Connor, A. P. Schoech, F. Hormozdiari, S. Gazal, N. Patterson and A. L. Price,
"Extreme polygenicity of complex traits is explained by negative selection", The American
Journal of Human Genetics 105(3) (2019), 456–476, https://doi.org/10.1016/j.ajhg.2019.07.003,
Appendix A, Equation A1, which is stated there for a random vector $\beta$ of causal effect
sizes, a fixed LD matrix $R$ and $\alpha = R\beta$, with $\mathbb E$ a uniform average across
SNPs. -/
noncomputable def effectiveNumber (P : Measure (Fin M → ℝ)) (R : Matrix (Fin M) (Fin M) ℝ) :
    ℝ :=
  3 * M / ((3 * ((M : ℝ)⁻¹ * ∑ i, ∫ b, (R *ᵥ b) i ^ 2 * b i ^ 2 ∂P) -
      2 * ((M : ℝ)⁻¹ * ∑ i, ∫ b, b i ^ 4 ∂P)) /
    ((M : ℝ)⁻¹ * ∑ i, ∫ b, (R *ᵥ b) i * b i ∂P) ^ 2)

/-- **Effective number without LD.** For every measure $P$ on $\mathbb R^M$ (in the model, the
law of the causal effects $\beta$), the effective number of independently associated SNPs with
the identity as LD matrix, $R = I$, is $M_e = 3M/\kappa$, where
$\kappa = \mathbb E(\beta^4)/\mathbb E(\beta^2)^2$, $\mathbb E$ is the average over a uniformly
random SNP of the integral against $P$, and a quotient with denominator $0$ is $0$.

Source: L. J. O'Connor, A. P. Schoech, F. Hormozdiari, S. Gazal, N. Patterson and A. L. Price,
"Extreme polygenicity of complex traits is explained by negative selection", The American
Journal of Human Genetics 105(3) (2019), 456–476, https://doi.org/10.1016/j.ajhg.2019.07.003,
Material and Methods, Equation 1, and Appendix A, the paragraph after Equation A2, which says
that the definitions agree when there is no LD between causal SNPs. -/
theorem effectiveNumber_one (P : Measure (Fin M → ℝ)) :
    effectiveNumber P 1 = 3 * M / (((M : ℝ)⁻¹ * ∑ i, ∫ b, b i ^ 4 ∂P) /
      ((M : ℝ)⁻¹ * ∑ i, ∫ b, b i ^ 2 ∂P) ^ 2) := by
  have h2 : ∀ b : Fin M → ℝ, ∀ i, b i ^ 2 * b i ^ 2 = b i ^ 4 := fun b i => by ring
  have h3 : ∀ b : Fin M → ℝ, ∀ i, b i * b i = b i ^ 2 := fun b i => by ring
  simp only [effectiveNumber, one_mulVec, h2, h3]
  ring

section RandomEffects

variable {ν : Fin M → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]

private lemma integrable_pow_of_le_four {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h4 : Integrable (fun x : ℝ => x ^ 4) μ) {c : ℕ} (hc : c ≤ 4) :
    Integrable (fun x : ℝ => x ^ c) μ := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add h4)
    (continuous_pow c).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have h4x : 0 ≤ x ^ 4 := by positivity
  rcases le_total |x| 1 with hx | hx
  · have : |x| ^ c ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
    simp only [Pi.add_apply]
    linarith
  · have h1 : |x| ^ c ≤ |x| ^ 4 := pow_le_pow_right₀ hx hc
    have h2 : |x| ^ 4 = x ^ 4 := by rw [pow_abs, abs_of_nonneg h4x]
    simp only [Pi.add_apply]
    linarith

private lemma prod_pow_add (b : Fin M → ℝ) (e f : Fin M → ℕ) :
    ∏ l, b l ^ (e + f) l = (∏ l, b l ^ e l) * ∏ l, b l ^ f l := by
  simp [pow_add, Finset.prod_mul_distrib]

private lemma prod_pow_single (b : Fin M → ℝ) (j : Fin M) (n : ℕ) :
    ∏ l, b l ^ (Pi.single j n : Fin M → ℕ) l = b j ^ n := by
  rw [Finset.prod_eq_single j (fun l _ hl => by simp [hl])
    (fun h => absurd (Finset.mem_univ j) h)]
  simp

private lemma integrable_prod_pow (h4 : ∀ i, Integrable (fun x : ℝ => x ^ 4) (ν i))
    {e : Fin M → ℕ} (he : ∀ l, e l ≤ 4) :
    Integrable (fun b : Fin M → ℝ => ∏ l, b l ^ e l) (Measure.pi ν) :=
  Integrable.fintype_prod (f := fun l x => x ^ e l)
    fun l => integrable_pow_of_le_four (h4 l) (he l)

private lemma integral_prod_pow (e : Fin M → ℕ) :
    ∫ b, ∏ l, b l ^ e l ∂Measure.pi ν = ∏ l, ∫ x, x ^ e l ∂ν l :=
  integral_fintype_prod_eq_prod (fun l x => x ^ e l)

-- The exponents of the monomial `b j * b k * b i ^ 2`.
private def expo (j k i : Fin M) : Fin M → ℕ :=
  Pi.single j 1 + Pi.single k 1 + Pi.single i 2

private lemma expo_le (j k i : Fin M) (l : Fin M) : expo j k i l ≤ 4 := by
  simp only [expo, Pi.add_apply, Pi.single_apply]
  split_ifs <;> omega

private lemma prod_pow_expo (b : Fin M → ℝ) (j k i : Fin M) :
    ∏ l, b l ^ expo j k i l = b j * b k * b i ^ 2 := by
  simp only [expo, prod_pow_add, prod_pow_single, pow_one]

private lemma integrable_monomial (h4 : ∀ i, Integrable (fun x : ℝ => x ^ 4) (ν i))
    (j k i : Fin M) :
    Integrable (fun b : Fin M → ℝ => b j * b k * b i ^ 2) (Measure.pi ν) := by
  simpa only [prod_pow_expo] using integrable_prod_pow h4 (expo_le j k i)

-- The moments `∫ b j * b k * b i ^ 2` of independent effects with mean `0`, second moments `s`
-- and fourth moments `3 * s ^ 2`.
private lemma integral_monomial (hmean : ∀ i, ∫ x, x ∂ν i = 0) {s : Fin M → ℝ}
    (hvar : ∀ i, ∫ x, x ^ 2 ∂ν i = s i) (hfourth : ∀ i, ∫ x, x ^ 4 ∂ν i = 3 * s i ^ 2)
    (j k i : Fin M) :
    ∫ b, b j * b k * b i ^ 2 ∂Measure.pi ν =
      if j = k then (if j = i then 3 * s i ^ 2 else s j * s i) else 0 := by
  simp_rw [← prod_pow_expo _ j k i]
  rw [integral_prod_pow]
  by_cases hjk : j = k
  · subst hjk
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_left_of_eq_true _ _ (eq_self j), ite_eq_left_of_eq_true _ _ (eq_self j),
        Finset.prod_eq_single j (fun l _ hl => by simp [expo, hl])
        (fun h => absurd (Finset.mem_univ j) h)]
      simp [expo, hfourth]
    · rw [ite_eq_left_of_eq_true _ _ (eq_self j), ite_eq_right_of_eq_false _ _ (eq_false hji),
        Finset.prod_eq_mul j i hji
        (fun l _ hl => by simp [expo, hl.1, hl.2])
        (fun h => absurd (Finset.mem_univ j) h) (fun h => absurd (Finset.mem_univ i) h)]
      simp [expo, hji, Ne.symm hji, hvar]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hjk)]
    by_cases hji : j = i
    · subst hji
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simp [expo, Ne.symm hjk, hmean]
    · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [expo, hjk, hji, hmean]

-- The exponents of the monomial `b j * b k`.
private def expoPair (j k : Fin M) : Fin M → ℕ :=
  Pi.single j 1 + Pi.single k 1

private lemma prod_pow_expoPair (b : Fin M → ℝ) (j k : Fin M) :
    ∏ l, b l ^ expoPair j k l = b j * b k := by
  simp only [expoPair, prod_pow_add, prod_pow_single, pow_one]

private lemma integrable_pair (h4 : ∀ i, Integrable (fun x : ℝ => x ^ 4) (ν i)) (j k : Fin M) :
    Integrable (fun b : Fin M → ℝ => b j * b k) (Measure.pi ν) := by
  have he : ∀ l, expoPair j k l ≤ 4 := fun l => by
    simp only [expoPair, Pi.add_apply, Pi.single_apply]
    split_ifs <;> omega
  simpa only [prod_pow_expoPair] using integrable_prod_pow h4 he

-- The second moments `∫ b j * b k` of independent effects with mean `0` and second moments `s`.
private lemma integral_pair (hmean : ∀ i, ∫ x, x ∂ν i = 0) {s : Fin M → ℝ}
    (hvar : ∀ i, ∫ x, x ^ 2 ∂ν i = s i) (j k : Fin M) :
    ∫ b, b j * b k ∂Measure.pi ν = if j = k then s k else 0 := by
  simp_rw [← prod_pow_expoPair _ j k]
  rw [integral_prod_pow]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left_of_eq_true _ _ (eq_self j),
      Finset.prod_eq_single j (fun l _ hl => by simp [expoPair, hl])
      (fun h => absurd (Finset.mem_univ j) h)]
    simp [expoPair, hvar]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hjk)]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [expoPair, hjk, hmean]

private lemma mulVec_mul_eq (R : Matrix (Fin M) (Fin M) ℝ) (b : Fin M → ℝ) (i : Fin M) :
    (R *ᵥ b) i * b i = ∑ j, R i j * (b j * b i) := by
  simp [mulVec, dotProduct, Finset.sum_mul, mul_assoc]

private lemma mulVec_sq_eq (R : Matrix (Fin M) (Fin M) ℝ) (b : Fin M → ℝ) (i : Fin M) :
    (R *ᵥ b) i ^ 2 = ∑ j, ∑ k, R i j * R i k * (b j * b k) := by
  simp only [mulVec, dotProduct, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private lemma mulVec_sq_mul_sq_eq (R : Matrix (Fin M) (Fin M) ℝ) (b : Fin M → ℝ) (i : Fin M) :
    (R *ᵥ b) i ^ 2 * b i ^ 2 = ∑ j, ∑ k, R i j * R i k * (b j * b k * b i ^ 2) := by
  rw [mulVec_sq_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma effectiveNumber_algebra (m H Q X : ℝ) (hm : m ≠ 0) :
    3 * m / ((3 * (m⁻¹ * (Q + 2 * X)) - 2 * (m⁻¹ * (3 * X))) / (m⁻¹ * H) ^ 2) =
      H ^ 2 / Q := by
  have h : 3 * (m⁻¹ * (Q + 2 * X)) - 2 * (m⁻¹ * (3 * X)) = 3 * m⁻¹ * Q := by ring
  rw [h, div_div_eq_mul_div]
  rcases eq_or_ne Q 0 with hQ | hQ
  · simp [hQ]
  · field_simp

variable (h4 : ∀ i, Integrable (fun x : ℝ => x ^ 4) (ν i)) (hmean : ∀ i, ∫ x, x ∂ν i = 0)
  {s : Fin M → ℝ} (hvar : ∀ i, ∫ x, x ^ 2 ∂ν i = s i)
  (hfourth : ∀ i, ∫ x, x ^ 4 ∂ν i = 3 * s i ^ 2)
include h4 hmean hvar

private lemma integral_mulVec_mul (R : Matrix (Fin M) (Fin M) ℝ) (i : Fin M) :
    ∫ b, (R *ᵥ b) i * b i ∂Measure.pi ν = R i i * s i := by
  simp_rw [mulVec_mul_eq]
  rw [integral_finsetSum _ (fun j _ => (integrable_pair h4 j i).const_mul _)]
  simp_rw [integral_const_mul, integral_pair hmean hvar]
  simp

private lemma integral_mulVec_sq (R : Matrix (Fin M) (Fin M) ℝ) (i : Fin M) :
    ∫ b, (R *ᵥ b) i ^ 2 ∂Measure.pi ν = ∑ j, R i j ^ 2 * s j := by
  simp_rw [mulVec_sq_eq]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _
    (fun k _ => (integrable_pair h4 j k).const_mul _))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun k _ => (integrable_pair h4 j k).const_mul _)]
  simp_rw [integral_const_mul, integral_pair hmean hvar]
  simp [sq]

include hfourth in
private lemma integral_mulVec_sq_mul_sq (R : Matrix (Fin M) (Fin M) ℝ) (i : Fin M) :
    ∫ b, (R *ᵥ b) i ^ 2 * b i ^ 2 ∂Measure.pi ν =
      s i * ∑ j, R i j ^ 2 * s j + 2 * R i i ^ 2 * s i ^ 2 := by
  simp_rw [mulVec_sq_mul_sq_eq]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _
    (fun k _ => (integrable_monomial h4 j k i).const_mul _))]
  have hj : ∀ j, ∫ b, ∑ k, R i j * R i k * (b j * b k * b i ^ 2) ∂Measure.pi ν =
      R i j ^ 2 * (s j * s i) + if j = i then 2 * R i i ^ 2 * s i ^ 2 else 0 := fun j => by
    rw [integral_finsetSum _ (fun k _ => (integrable_monomial h4 j k i).const_mul _)]
    simp_rw [integral_const_mul, integral_monomial hmean hvar hfourth]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    split_ifs with hji
    · subst hji
      ring
    · ring
  simp_rw [hj]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

omit h4 in
include hfourth in
private lemma integral_pow_four (i : Fin M) :
    ∫ b, b i ^ 4 ∂Measure.pi ν = 3 * s i ^ 2 := by
  have : ∀ b : Fin M → ℝ, b i ^ 4 = b i * b i * b i ^ 2 := fun b => by ring
  simp_rw [this, integral_monomial hmean hvar hfourth]
  simp

include hfourth in
/-- **Effective number in the random-effects model.** Let $\nu_1, \dots, \nu_M$ be probability
measures on $\mathbb R$ with finite fourth moments, mean $0$, second moments $\sigma_i^2$ and
fourth moments $3\sigma_i^4$ (as for normal laws $\mathcal N(0, \sigma_i^2)$), and let the
causal effects $\beta$ have the product law $P = \nu_1 \otimes \dots \otimes \nu_M$, so that they
are independent. Let $R$ be a real $M \times M$ matrix with $R_{ii} = 1$ for every $i$ (in the
model, the LD matrix), $\alpha = R\beta$, and $h^2 = \sum_i \sigma_i^2$. Then
$M\,\mathbb E(\alpha\beta) = h^2$, where $\mathbb E$ is the average over a uniformly random SNP
of the integral against $P$; the expectation of $\alpha_i^2$ is
$\int \alpha_i^2 \, dP(\beta) = \sum_j R_{ij}^2 \sigma_j^2$ for every $i$; and the effective
number of independently associated SNPs is $M_e = h^2/\mathbb E_{h^2}(\alpha^2)$, where
$\mathbb E_{h^2}(\alpha^2) = h^{-2} \sum_i \sigma_i^2 \int \alpha_i^2 \, dP(\beta)$ is the
average unit of heritability, and

$$M_e = \frac{\bigl(\sum_i \sigma_i^2\bigr)^2}{\sum_i \sigma_i^2 \sum_j R_{ij}^2 \sigma_j^2},$$

a quotient with denominator $0$ being $0$.

Source: L. J. O'Connor, A. P. Schoech, F. Hormozdiari, S. Gazal, N. Patterson and A. L. Price,
"Extreme polygenicity of complex traits is explained by negative selection", The American
Journal of Human Genetics 105(3) (2019), 456–476, https://doi.org/10.1016/j.ajhg.2019.07.003,
Appendix A, before Equation A1 ($h^2 = M\,\mathbb E(\alpha\beta)$), Equation A3
($h^2 = \operatorname{Tr}(\Sigma)$), and "Equivalence of $M_e$ Definitions", Equations A22–A26.

Source's version: the source takes $\beta \sim \mathcal N(0, \Sigma)$ with $\Sigma$ diagonal and
uses $R_{ii} = 1$ in Equation A23; only the independence of the effects, their means and their
second and fourth moments are used here. -/
theorem effectiveNumber_pi {R : Matrix (Fin M) (Fin M) ℝ} (hR : ∀ i, R i i = 1) :
    (M : ℝ) * ((M : ℝ)⁻¹ * ∑ i, ∫ b, (R *ᵥ b) i * b i ∂Measure.pi ν) = ∑ i, s i ∧
    (∀ i, ∫ b, (R *ᵥ b) i ^ 2 ∂Measure.pi ν = ∑ j, R i j ^ 2 * s j) ∧
    effectiveNumber (Measure.pi ν) R =
      (∑ i, s i) / ((∑ i, s i * ∫ b, (R *ᵥ b) i ^ 2 ∂Measure.pi ν) / ∑ i, s i) ∧
    effectiveNumber (Measure.pi ν) R = (∑ i, s i) ^ 2 / ∑ i, s i * ∑ j, R i j ^ 2 * s j := by
  have hE1 : ∀ i, ∫ b, (R *ᵥ b) i * b i ∂Measure.pi ν = s i := fun i => by
    rw [integral_mulVec_mul h4 hmean hvar, hR, one_mul]
  have hformula : effectiveNumber (Measure.pi ν) R =
      (∑ i, s i) ^ 2 / ∑ i, s i * ∑ j, R i j ^ 2 * s j := by
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM
      simp [effectiveNumber]
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    simp only [effectiveNumber, integral_mulVec_sq_mul_sq h4 hmean hvar hfourth,
      integral_pow_four hmean hvar hfourth, hE1, hR, one_pow, mul_one]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact effectiveNumber_algebra _ _ _ _ hM'
  refine ⟨?_, integral_mulVec_sq h4 hmean hvar R, ?_, hformula⟩
  · simp_rw [hE1]
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM
      simp
    · have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      field_simp
  · rw [hformula]
    simp_rw [integral_mulVec_sq h4 hmean hvar R]
    rw [div_div_eq_mul_div, sq]

include hfourth in
/-- **Effective number in the random-effects model without LD.** Let the causal effects $\beta$
be independent, with laws $\nu_1, \dots, \nu_M$ that are probability measures on $\mathbb R$
with finite fourth moments, mean $0$, second moments $\sigma_i^2$ and fourth moments
$3\sigma_i^4$ (as for normal laws $\mathcal N(0, \sigma_i^2)$), and let the LD matrix be the
identity, $R = I$. Then the effective number of independently associated SNPs is

$$M_e = \frac{\bigl(\sum_i \sigma_i^2\bigr)^2}{\sum_i \sigma_i^4}
= \frac{h^2}{\mathbb E_{h^2}(\sigma^2)}, \qquad
\mathbb E_{h^2}(\sigma^2) = \frac{\sum_i \sigma_i^4}{\sum_i \sigma_i^2},$$

where $h^2 = \sum_i \sigma_i^2$ and a quotient with denominator $0$ is $0$; and if all the
$\sigma_i^2$ are equal to one nonzero number, then $M_e = M$.

Source: L. J. O'Connor, A. P. Schoech, F. Hormozdiari, S. Gazal, N. Patterson and A. L. Price,
"Extreme polygenicity of complex traits is explained by negative selection", The American
Journal of Human Genetics 105(3) (2019), 456–476, https://doi.org/10.1016/j.ajhg.2019.07.003,
Appendix A, Equations A3–A5, and the remark after Equation A3 that $\Sigma \propto I$ gives
$M_e' = M$, where $M_e'$ is the effective number of causal SNPs, equal to $M_e$ without LD.

Source's version: the source takes $\beta \sim \mathcal N(0, \Sigma)$ with $\Sigma$ diagonal;
only the independence of the effects, their means and their second and fourth moments are used
here. -/
theorem effectiveNumber_pi_one :
    effectiveNumber (Measure.pi ν) 1 = (∑ i, s i) ^ 2 / ∑ i, s i ^ 2 ∧
    effectiveNumber (Measure.pi ν) 1 = (∑ i, s i) / ((∑ i, s i ^ 2) / ∑ i, s i) ∧
    ∀ c : ℝ, c ≠ 0 → (∀ i, s i = c) → effectiveNumber (Measure.pi ν) 1 = M := by
  have h1 : effectiveNumber (Measure.pi ν) 1 = (∑ i, s i) ^ 2 / ∑ i, s i ^ 2 := by
    rw [(effectiveNumber_pi h4 hmean hvar hfourth (R := 1) (fun i => one_apply_eq i)).2.2.2]
    have hone : ∀ i, ∑ j, (1 : Matrix (Fin M) (Fin M) ℝ) i j ^ 2 * s j = s i := fun i => by
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [one_apply_ne (Ne.symm hj)]; ring)
        (by simp), one_apply_eq]
      ring
    simp_rw [hone, ← sq]
  refine ⟨h1, ?_, fun c hc hs => ?_⟩
  · rw [h1, div_div_eq_mul_div, sq]
  · rw [h1]
    simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM
      simp
    · have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      field_simp

include hfourth in
/-- **Bound on discoverable heritability.** Let the causal effects $\beta$ be independent, with
laws $\nu_1, \dots, \nu_M$ that are probability measures on $\mathbb R$ with finite fourth
moments, mean $0$, second moments $\sigma_i^2$ and fourth moments $3\sigma_i^4$ (as for normal
laws $\mathcal N(0, \sigma_i^2)$); let $R$ be a real $M \times M$ matrix with $R_{ii} = 1$ for
every $i$ (in the model, the LD matrix), $\alpha = R\beta$ and $h^2 = \sum_i \sigma_i^2$; and let
$T > 0$. Then the heritability-weighted probability
$P_{h^2}(\alpha^2 > T) = h^{-2} \sum_i \sigma_i^2 \, P(\alpha_i^2 > T)$ that a component of
heritability lies at a SNP whose squared marginal effect exceeds $T$, where $P$ is the law of
$\beta$, satisfies

$$P_{h^2}(\alpha^2 > T) \le \frac{\mathbb E_{h^2}(\alpha^2)}{T} = \frac{h^2}{M_e\, T},$$

where $\mathbb E_{h^2}(\alpha^2) = h^{-2} \sum_i \sigma_i^2 \int \alpha_i^2 \, dP(\beta)$ is the
average unit of heritability, $M_e$ is the effective number of independently associated SNPs
and a quotient with denominator $0$ is $0$.

Source: L. J. O'Connor, A. P. Schoech, F. Hormozdiari, S. Gazal, N. Patterson and A. L. Price,
"Extreme polygenicity of complex traits is explained by negative selection", The American
Journal of Human Genetics 105(3) (2019), 456–476, https://doi.org/10.1016/j.ajhg.2019.07.003,
Appendix A, "Properties of $M_e$" (Missing Heritability), Equation A7, with Equation A4. -/
theorem heritabilityFraction_le {R : Matrix (Fin M) (Fin M) ℝ} (hR : ∀ i, R i i = 1) {T : ℝ}
    (hT : 0 < T) :
    (∑ i, s i * (Measure.pi ν).real {b | T < (R *ᵥ b) i ^ 2}) / ∑ i, s i ≤
      ((∑ i, s i * ∫ b, (R *ᵥ b) i ^ 2 ∂Measure.pi ν) / ∑ i, s i) / T ∧
    ((∑ i, s i * ∫ b, (R *ᵥ b) i ^ 2 ∂Measure.pi ν) / ∑ i, s i) / T =
      (∑ i, s i) / (effectiveNumber (Measure.pi ν) R * T) := by
  have hs : ∀ i, 0 ≤ s i := fun i => hvar i ▸ integral_nonneg fun x => sq_nonneg x
  have hint : ∀ i, Integrable (fun b : Fin M → ℝ => (R *ᵥ b) i ^ 2) (Measure.pi ν) := by
    intro i
    simp_rw [mulVec_sq_eq]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _
      fun k _ => (integrable_pair h4 j k).const_mul _
  refine ⟨?_, ?_⟩
  · have hmarkov : ∀ i, (Measure.pi ν).real {b | T < (R *ᵥ b) i ^ 2} ≤
        (∫ b, (R *ᵥ b) i ^ 2 ∂Measure.pi ν) / T := by
      intro i
      rw [le_div_iff₀ hT, mul_comm]
      refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun b => sq_nonneg _) (hint i) T)
      exact mul_le_mul_of_nonneg_left
        (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun b hb => hb.le)) hT.le
    rw [div_right_comm]
    refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => hs i)
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hmarkov i) (hs i)
  · rw [(effectiveNumber_pi h4 hmean hvar hfourth hR).2.2.1]
    set A := ∑ i, s i * ∫ b, (R *ᵥ b) i ^ 2 ∂Measure.pi ν
    set H := ∑ i, s i
    rcases eq_or_ne H 0 with hH | hH
    · simp [hH]
    rcases eq_or_ne A 0 with hA | hA
    · simp [hA]
    field_simp

include hfourth in
/-- **Infinitesimal limit.** Let $X$ be a real $N \times M$ genotype matrix of $N \ge 1$
individuals at $M$ SNPs that is standardized, in that every column has sum $0$ and sum of
squares $N$, and let $R_{jk} = \frac1N \sum_n X_{nj} X_{nk}$ be its LD matrix and
$\ell_j = \sum_k R_{jk}^2$ the LD score of SNP $j$. Let the causal effects $\beta$ be
independent, with laws $\nu_1, \dots, \nu_M$ that are probability measures on $\mathbb R$ with
finite fourth moments, mean $0$, one common second moment $\sigma^2 \ne 0$ and fourth moment
$3\sigma^4$ (as for normal laws $\mathcal N(0, \sigma^2)$). Then the effective number of
independently associated SNPs is the number of SNPs divided by the mean LD score,
$M_e = M/\bar\ell$ with $\bar\ell = \frac1M \sum_j \ell_j$, a quotient with denominator $0$
being $0$.

Source: L. J. O'Connor, A. P. Schoech, F. Hormozdiari, S. Gazal, N. Patterson and A. L. Price,
"Extreme polygenicity of complex traits is explained by negative selection", The American
Journal of Human Genetics 105(3) (2019), 456–476, https://doi.org/10.1016/j.ajhg.2019.07.003,
Appendix A, "Properties of $M_e$" (Effective Number of Independent SNPs), with Equation A10.

Source's version: the source states that $M_e$ equals the number of SNPs divided by the average
LD score under an infinitesimal model, where every SNP is causal with a normally distributed
effect; the theorem needs the effects to have one common variance, without which the equality
can fail. -/
theorem effectiveNumber_pi_ldCorr {N : ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    (hX : IsStandardized X) (hN : N ≠ 0) {c : ℝ} (hc : c ≠ 0) (hs : ∀ i, s i = c) :
    effectiveNumber (Measure.pi ν) (Matrix.of (ldCorr X)) = M / meanLDScore X := by
  rw [(effectiveNumber_pi h4 hmean hvar hfourth (R := Matrix.of (ldCorr X))
    (fun i => by simpa using hX.ldCorr_self hN i)).2.2.2]
  have hden : ∑ i, s i * ∑ j, Matrix.of (ldCorr X) i j ^ 2 * s j = c ^ 2 * ∑ i, ldScore X i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hs, of_apply, ldScore]
    rw [← Finset.sum_mul]
    ring
  rw [hden]
  simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, meanLDScore]
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    simp
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rcases eq_or_ne (∑ i, ldScore X i) 0 with hL | hL
  · simp [hL]
  field_simp

end RandomEffects

/-- **Normality alone does not give the infinitesimal limit.** Let $X$ be a real $N \times 2$
genotype matrix of $N \ge 1$ individuals at two SNPs that is standardized, in that both columns
have sum $0$ and sum of squares $N$, and whose columns are uncorrelated,
$\sum_n X_{n1} X_{n2} = 0$, with LD matrix $R_{jk} = \frac1N \sum_n X_{nj} X_{nk}$. Let the two
causal effects be independent, with laws that are probability measures on
$\mathbb R$ with finite fourth moments and mean $0$, second moments $c$ and $4c$ for a number
$c \ne 0$, and fourth moments $3c^2$ and $3(4c)^2$ (as for normal laws $\mathcal N(0, c)$ and
$\mathcal N(0, 4c)$). Then the effective number of independently associated SNPs is
$M_e = 25/17$, while the number of SNPs divided by the mean LD score is $2$.

Source: L. J. O'Connor, A. P. Schoech, F. Hormozdiari, S. Gazal, N. Patterson and A. L. Price,
"Extreme polygenicity of complex traits is explained by negative selection", The American
Journal of Human Genetics 105(3) (2019), 456–476, https://doi.org/10.1016/j.ajhg.2019.07.003,
Appendix A, "Properties of $M_e$" (Effective Number of Independent SNPs), which states that
$M_e$ equals the number of SNPs divided by the average LD score under an infinitesimal model
with normally distributed effects; the example, which shows that this needs the effects to have
one common variance, is derived here. -/
theorem effectiveNumber_pi_ldCorr_two {ν : Fin 2 → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
    (h4 : ∀ i, Integrable (fun x : ℝ => x ^ 4) (ν i)) (hmean : ∀ i, ∫ x, x ∂ν i = 0) {c : ℝ}
    (hc : c ≠ 0) (hvar₀ : ∫ x, x ^ 2 ∂ν 0 = c) (hvar₁ : ∫ x, x ^ 2 ∂ν 1 = 4 * c)
    (hfourth₀ : ∫ x, x ^ 4 ∂ν 0 = 3 * c ^ 2) (hfourth₁ : ∫ x, x ^ 4 ∂ν 1 = 3 * (4 * c) ^ 2)
    {N : ℕ} {X : Matrix (Fin N) (Fin 2) ℝ} (hX : IsStandardized X) (hN : N ≠ 0)
    (huncorr : ∑ n, X n 0 * X n 1 = 0) :
    effectiveNumber (Measure.pi ν) (Matrix.of (ldCorr X)) = 25 / 17 ∧
      2 / meanLDScore X = 2 := by
  set s : Fin 2 → ℝ := ![c, 4 * c]
  have hvar : ∀ i, ∫ x, x ^ 2 ∂ν i = s i := by
    simp only [Fin.forall_fin_two]
    exact ⟨hvar₀, hvar₁⟩
  have hfourth : ∀ i, ∫ x, x ^ 4 ∂ν i = 3 * s i ^ 2 := by
    simp only [Fin.forall_fin_two]
    exact ⟨hfourth₀, hfourth₁⟩
  have hself : ∀ i, ldCorr X i i = 1 := hX.ldCorr_self hN
  have h01 : ldCorr X 0 1 = 0 := by simp [ldCorr, huncorr]
  have h10 : ldCorr X 1 0 = 0 := by
    simp only [ldCorr]
    rw [Finset.sum_congr rfl fun n _ => mul_comm (X n 1) (X n 0), huncorr, zero_div]
  refine ⟨?_, ?_⟩
  · rw [(effectiveNumber_pi h4 hmean hvar hfourth (R := Matrix.of (ldCorr X))
      (fun i => by simpa using hself i)).2.2.2]
    simp only [Fin.sum_univ_two, of_apply, hself, h01, h10, s]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  · simp only [meanLDScore, ldScore, Fin.sum_univ_two, hself, h01, h10]
    norm_num

end Domains.Biology.StatisticalGenetics.EffectivePolygenicity
