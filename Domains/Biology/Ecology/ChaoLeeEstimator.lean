/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.DirichletMultinomialMarginal

/-! # The Chao–Lee species-richness estimator from add-λ and Turing–Good estimates

A population holds an unknown number $T$ of species. A sample of size $n$ sees $N$ distinct species,
$n_1$ of them exactly once. Two estimates of the probability mass of the unseen species are the
Turing–Good estimate $\widehat U_{TG} = n_1/n$ and the extended add-$\lambda$ estimate
$\widehat U_\lambda(T) = (T - N)\lambda/(T\lambda + n)$, which adds $\lambda > 0$ to the count of
each of $T$ species. For $n_1 < n$ the two agree at exactly one $T$ with $T\lambda + n \ne 0$, the
Chao–Lee estimator with squared coefficient of variation $\gamma^2 = 1/\lambda$; for $n_1 = n$ and
$N \ge 0$ they agree nowhere. Under a symmetric Dirichlet prior with parameter $\lambda$ on the
species proportions, the posterior given the species counts $m_i$ is Dirichlet with parameters
$m_i + \lambda$, and its means are the add-$\lambda$ estimates.

## Main results

- `addLambdaUnseen_eq_turingGood_iff`: for $\lambda > 0$ and $n > 0$, if $n_1 < n$ the equation
  $\widehat U_\lambda(T) = \widehat U_{TG}$ has the unique solution $n(N + n_1/\lambda)/(n - n_1)$
  among the real $T$ with $T\lambda + n \ne 0$, which is the Chao–Lee estimator with
  $\gamma^2 = 1/\lambda$; if $n_1 = n$ and $N \ge 0$ it has no real solution, and
  $\widehat U_\lambda(T) < 1$ for every $T \ge 0$.
- `sq_coefficientOfVariation`: for proportions $p_1, \dots, p_T$ summing to $1$, the squared
  coefficient of variation is $T\sum_k p_k^2 - 1$.
- `dirichlet_posterior`: for $\lambda > 0$ the posterior of a symmetric Dirichlet prior given the
  counts $m_i$ is Dirichlet with parameters $m_i + \lambda$, with its first and second moments and
  $\sum_k \mathbb E(p_k^2)$.

## Notes

The undocumented helpers `addLambdaUnseen`, `turingGood` and `chaoLee` are the add-$\lambda$
estimate of the unseen mass, the Turing–Good estimate and the Chao–Lee estimator; quotients by $0$
are read as $0$, so the reconciliation excludes the real $T$ with $T\lambda + n = 0$. The posterior
is the prior weighted by the likelihood of the counts and normalized; the multinomial coefficient of
the likelihood is a constant and cancels.

## References

- L. Cecconi, A. Gandolfi and C. C. A. Sastri, "A new estimator for the number of species in a
  population", arXiv:0804.1030v1 (2008), read: Section 2 (Eqs. (3)–(4)), Section 3 (Lemma 3.1),
  Section 4 and Appendix 1.
- The published version, *Sankhyā A* 74(1) (2012), 80–100, doi:10.1007/s13171-012-0012-x, was not
  read.
-/

@[expose] public section

namespace Domains.Biology.Ecology.ChaoLeeEstimator

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

-- The extended add-`λ` estimate `(T - N) λ / (T λ + n)` of the unseen probability mass, for `N`
-- observed species in a sample of size `n` and a real number `T` of species.
@[nolint docBlame]
noncomputable def addLambdaUnseen (N n lam T : ℝ) : ℝ := (T - N) * lam / (T * lam + n)

-- The Turing–Good estimate `n₁ / n` of the unseen probability mass.
@[nolint docBlame]
noncomputable def turingGood (n n₁ : ℝ) : ℝ := n₁ / n

-- The Chao–Lee estimator `N / (1 - Û) + n Û / (1 - Û) γ²`, with `Û` the Turing–Good estimate and
-- `γsq` the squared coefficient of variation.
@[nolint docBlame]
noncomputable def chaoLee (N n n₁ γsq : ℝ) : ℝ :=
  N / (1 - turingGood n n₁) + n * turingGood n n₁ / (1 - turingGood n n₁) * γsq

/-- **Reconciliation of the add-λ and Turing–Good estimates: the Chao–Lee estimator.** A sample of
size $n > 0$ from a population of species sees $N$ distinct species, $n_1$ of them exactly once,
where $n$, $N$ and $n_1$ are taken as real numbers. Let $\widehat U_{TG} = n_1/n$ be the
Turing–Good estimate of the probability mass of the unseen species, and for $\lambda > 0$ and a real
number $T$ of species let

$$\widehat U_\lambda(T) = \frac{(T - N)\lambda}{T\lambda + n},$$

read as $0$ when $T\lambda + n = 0$, be the extended add-$\lambda$ estimate, which adds $\lambda$ to
the count of each of $T$ species. Let

$$\widehat T_{CL}(\gamma^2) = \frac{N}{1 - \widehat U_{TG}}
  + \frac{n\widehat U_{TG}}{1 - \widehat U_{TG}}\,\gamma^2$$

be the Chao–Lee estimator for a squared coefficient of variation $\gamma^2$. Then:

- if $n_1 < n$, then for every real $T$ with $T\lambda + n \ne 0$,
  $\widehat U_\lambda(T) = \widehat U_{TG}$ if and only if $T = \widehat T_\lambda$, where

$$\widehat T_\lambda = n\,\frac{N + n_1/\lambda}{n - n_1}
  = \frac{N + n\widehat U_{TG}/\lambda}{1 - \widehat U_{TG}} = \widehat T_{CL}(1/\lambda);$$

  also $\widehat T_{CL}(0) = N/(1 - \widehat U_{TG})$;
- if $n_1 = n$ and $N \ge 0$, then $1 - \widehat U_{TG} = 0$ (the denominator of
  $\widehat T_{CL}$), $\widehat U_\lambda(T) \ne \widehat U_{TG}$ for every real $T$, and
  $\widehat U_\lambda(T) < 1$ for every $T \ge 0$.

Source: L. Cecconi, A. Gandolfi and C. C. A. Sastri, "A new estimator for the number of species in a
population", arXiv:0804.1030v1 (2008), Section 2, Eq. (3) (the Chao–Lee estimator), and Section 3,
Eqs. (8)–(9) and Lemma 3.1, which are stated there for the number $T$ of species, with (8) solved
for $T$; the statement for real $T$ with $T\lambda + n \ne 0$, real $n > 0$, $n_1$ and $N$, and
$\lambda > 0$, the value $\widehat T_{CL}(0)$, and the case $n_1 = n$ are derived here. -/
theorem addLambdaUnseen_eq_turingGood_iff {N n n₁ lam : ℝ} (hlam : 0 < lam) (hn : 0 < n) :
    (n₁ < n →
      (∀ T : ℝ, T * lam + n ≠ 0 →
        (addLambdaUnseen N n lam T = turingGood n n₁ ↔ T = n * (N + n₁ / lam) / (n - n₁))) ∧
      n * (N + n₁ / lam) / (n - n₁) = (N + n * turingGood n n₁ / lam) / (1 - turingGood n n₁) ∧
      n * (N + n₁ / lam) / (n - n₁) = chaoLee N n n₁ (1 / lam) ∧
      chaoLee N n n₁ 0 = N / (1 - turingGood n n₁)) ∧
    (n₁ = n → 0 ≤ N →
      1 - turingGood n n₁ = 0 ∧
      (∀ T : ℝ, addLambdaUnseen N n lam T ≠ turingGood n n₁) ∧
      ∀ T : ℝ, 0 ≤ T → addLambdaUnseen N n lam T < 1) := by
  refine ⟨fun h1 => ?_, fun h1 hN => ?_⟩
  · have hd : 0 < n - n₁ := sub_pos.2 h1
    have hU : 1 - turingGood n n₁ = (n - n₁) / n := by
      unfold turingGood
      field_simp
    refine ⟨fun T hT => ?_, ?_, ?_, ?_⟩
    · unfold addLambdaUnseen turingGood
      rw [div_eq_div_iff hT hn.ne', eq_div_iff hd.ne']
      constructor
      · intro h
        field_simp
        nlinarith [h]
      · intro h
        field_simp at h
        nlinarith [h]
    · rw [hU]
      unfold turingGood
      field_simp
    · unfold chaoLee
      rw [hU]
      unfold turingGood
      field_simp
    · unfold chaoLee
      ring
  · subst n₁
    have hT1 : turingGood n n = 1 := div_self hn.ne'
    refine ⟨by rw [hT1, sub_self], fun T hT => ?_, fun T hT => ?_⟩
    · rw [hT1] at hT
      unfold addLambdaUnseen at hT
      by_cases h0 : T * lam + n = 0
      · rw [h0, div_zero] at hT
        exact zero_ne_one hT
      · rw [div_eq_one_iff_eq h0] at hT
        nlinarith [mul_nonneg hN hlam.le]
    · unfold addLambdaUnseen
      have hpos : 0 < T * lam + n := by positivity
      rw [div_lt_one hpos]
      nlinarith [mul_nonneg hN hlam.le]

/-- **The squared coefficient of variation of species proportions.** Let $T \ge 1$ and let
$p_1, \dots, p_T$ be real numbers with $\sum_k p_k = 1$, such as the proportions of $T$ species,
with mean $1/T$. Their squared coefficient of variation, the variance $\frac1T\sum_k(p_k - 1/T)^2$
divided by the squared mean $1/T^2$, is

$$\gamma^2 = T\sum_{k=1}^T p_k^2 - 1.$$

Source: L. Cecconi, A. Gandolfi and C. C. A. Sastri, "A new estimator for the number of species in a
population", arXiv:0804.1030v1 (2008), Section 2, Eq. (4), which is stated there for the
probabilities $p_1, \dots, p_T$ of the $T$ species of the population; the statement for any real
numbers summing to $1$ is derived here. -/
theorem sq_coefficientOfVariation {T : ℕ} (hT : 0 < T) (p : Fin T → ℝ) (hp : ∑ k, p k = 1) :
    ((∑ k, (p k - 1 / T) ^ 2) / T) / (1 / T) ^ 2 = T * ∑ k, p k ^ 2 - 1 := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hexp : ∑ k, (p k - 1 / T) ^ 2 = ∑ k, p k ^ 2 - 1 / T := by
    have : ∀ k, (p k - 1 / T) ^ 2 = p k ^ 2 - 2 / T * p k + 1 / T ^ 2 := fun k => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [hexp]
  field_simp

-- Second moments of the Dirichlet distribution: `E(θᵢ θⱼ) = αᵢ (αⱼ + [j = i]) / (α₀ (α₀ + 1))`,
-- as a lower integral.
private theorem lintegral_mul_dirichletMeasure {K : ℕ} {α : Fin (K + 1) → ℝ}
    (hα : ∀ i, 0 < α i) (i j : Fin (K + 1)) :
    ∫⁻ θ, ENNReal.ofReal (θ i) * ENNReal.ofReal (θ j) ∂dirichletMeasure α =
      ENNReal.ofReal (α i * (α j + if j = i then 1 else 0) /
        ((∑ l, α l) * (∑ l, α l + 1))) := by
  classical
  set c₁ : Fin (K + 1) → ℕ := fun l => (fun _ => 0) l + if l = i then 1 else 0 with hc₁
  set c₂ : Fin (K + 1) → ℕ := fun l => c₁ l + if l = j then 1 else 0 with hc₂
  have hprod : ∀ θ : Fin (K + 1) → ℝ,
      ∏ l, ENNReal.ofReal (θ l) ^ c₂ l = ENNReal.ofReal (θ i) * ENNReal.ofReal (θ j) := by
    intro θ
    simp only [hc₂, hc₁, zero_add, pow_add, Finset.prod_mul_distrib]
    simp [pow_ite, Finset.prod_ite_eq']
  have hfun : (fun θ : Fin (K + 1) → ℝ => ENNReal.ofReal (θ i) * ENNReal.ofReal (θ j)) =
      fun θ => ∏ l, ENNReal.ofReal (θ l) ^ c₂ l := funext fun θ => (hprod θ).symm
  rw [hfun, lintegral_prod_pow_dirichletMeasure hα c₂, hc₂,
    dirichletMarginal_add_indicator hα, hc₁, dirichletMarginal_add_indicator hα,
    dirichletMarginal_zero hα]
  have hA : 0 < ∑ l, α l := Finset.sum_pos (fun l _ => hα l) Finset.univ_nonempty
  congr 1
  simp only [Nat.cast_zero, add_zero, Finset.sum_const_zero, Nat.cast_ite, Nat.cast_one, zero_add,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

/-- **The Dirichlet posterior of the add-λ estimate and its moments.** Let $T = K + 1$ species have
counts $m_1, \dots, m_T$ in a sample, with $n = \sum_i m_i$ and $q = \sum_i m_i^2$, and let
$\lambda > 0$. Let the prior on the species proportions be the symmetric Dirichlet distribution
$\mathrm{Dir}(\lambda, \dots, \lambda)$, a probability measure on $\mathbb R^T$ concentrated on the
proportions $p_i > 0$ with $\sum_i p_i = 1$, whose density is proportional to
$\prod_i p_i^{\lambda - 1}$ there. Let the posterior be the prior weighted by the likelihood
$\prod_i \max(p_i, 0)^{m_i}$ of the counts and normalized to total mass $1$. Then:

- the posterior is the Dirichlet distribution with parameters $m_i + \lambda$;
- under it, for all species $i$, $j \ne i$ and $k$,

$$\mathbb E(p_i) = \frac{m_i + \lambda}{T\lambda + n}, \qquad
  \mathbb E(p_i p_j) = \frac{(m_i + \lambda)(m_j + \lambda)}{(T\lambda + n + 1)(T\lambda + n)},
  \qquad
  \mathbb E(p_k^2) = \frac{(m_k + \lambda + 1)(m_k + \lambda)}{(T\lambda + n + 1)(T\lambda + n)};$$

- and

$$\sum_{k=1}^T \mathbb E(p_k^2)
  = \frac{q + n(2\lambda + 1) + T(\lambda^2 + \lambda)}{(T\lambda + n + 1)(T\lambda + n)}.$$

The posterior means are the add-$\lambda$ estimates $(m_i + \lambda)/(T\lambda + n)$, whose
pseudocount $\lambda$ is the parameter of the prior.

Source: L. Cecconi, A. Gandolfi and C. C. A. Sastri, "A new estimator for the number of species in a
population", arXiv:0804.1030v1 (2008), Section 4, Eq. (12) (the posterior), and Appendix 1, Theorem
7.1 and Lemmas 7.1–7.3 (the moments and their sum), which are stated there for $\lambda \ge 1$; the
statement for every $\lambda > 0$ is derived here. -/
theorem dirichlet_posterior {K : ℕ} (m : Fin (K + 1) → ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ((((dirichletMeasure fun _ : Fin (K + 1) => lam).withDensity
        fun θ => ∏ i, ENNReal.ofReal (θ i) ^ m i) Set.univ)⁻¹ •
      (dirichletMeasure fun _ : Fin (K + 1) => lam).withDensity
        fun θ => ∏ i, ENNReal.ofReal (θ i) ^ m i) =
        dirichletMeasure (fun i => lam + m i) ∧
    (∀ i, ∫ θ, θ i ∂dirichletMeasure (fun i => lam + m i) =
      (m i + lam) / ((K + 1) * lam + ∑ l, (m l : ℝ))) ∧
    (∀ i j, i ≠ j → ∫ θ, θ i * θ j ∂dirichletMeasure (fun i => lam + m i) =
      (m i + lam) * (m j + lam) /
        (((K + 1) * lam + ∑ l, (m l : ℝ) + 1) * ((K + 1) * lam + ∑ l, (m l : ℝ)))) ∧
    (∀ k, ∫ θ, θ k ^ 2 ∂dirichletMeasure (fun i => lam + m i) =
      (m k + lam + 1) * (m k + lam) /
        (((K + 1) * lam + ∑ l, (m l : ℝ) + 1) * ((K + 1) * lam + ∑ l, (m l : ℝ)))) ∧
    ∑ k, ∫ θ, θ k ^ 2 ∂dirichletMeasure (fun i => lam + m i) =
      (∑ l, (m l : ℝ) ^ 2 + (∑ l, (m l : ℝ)) * (2 * lam + 1) + (K + 1) * (lam ^ 2 + lam)) /
        (((K + 1) * lam + ∑ l, (m l : ℝ) + 1) * ((K + 1) * lam + ∑ l, (m l : ℝ))) := by
  set α : Fin (K + 1) → ℝ := fun i => lam + m i with hα_def
  have hα : ∀ i, 0 < α i := fun i => by simp only [hα_def]; positivity
  have hsum : ∑ l, α l = (K + 1) * lam + ∑ l, (m l : ℝ) := by
    simp only [hα_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hA : 0 < ∑ l, α l := Finset.sum_pos (fun l _ => hα l) Finset.univ_nonempty
  have hprob := isProbabilityMeasure_dirichletMeasure hα
  have hnn : ∀ᵐ θ ∂dirichletMeasure α, ∀ l, 0 ≤ θ l :=
    (ae_dirichletMeasure α).mono fun θ h l => (h.1 l).le
  -- Second moments as Bochner integrals.
  have hsecond : ∀ i j, ∫ θ, θ i * θ j ∂dirichletMeasure α =
      α i * (α j + if j = i then 1 else 0) / ((∑ l, α l) * (∑ l, α l + 1)) := by
    intro i j
    rw [integral_eq_lintegral_of_nonneg_ae (hnn.mono fun θ h => mul_nonneg (h i) (h j))
      ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable]
    rw [lintegral_congr_ae (hnn.mono fun θ h => ENNReal.ofReal_mul (h i)),
      lintegral_mul_dirichletMeasure hα i j, ENNReal.toReal_ofReal]
    have : 0 ≤ α j + if j = i then 1 else 0 := by
      have := (hα j).le
      split_ifs <;> linarith
    positivity
  refine ⟨?_, fun i => ?_, fun i j hij => ?_, fun k => ?_, ?_⟩
  · have hw := withDensity_prod_pow_dirichletMeasure (fun _ => hlam) m
    rw [hw, smul_apply, measure_univ, smul_eq_mul, mul_one, smul_smul]
    have hZ := multiBeta_pos (α := fun _ : Fin (K + 1) => lam) (fun _ => hlam) (Nat.succ_ne_zero K)
    have hZk := multiBeta_pos (α := fun i : Fin (K + 1) => lam + m i) hα (Nat.succ_ne_zero K)
    rw [ENNReal.inv_mul_cancel (by simp [div_pos hZk hZ]) ENNReal.ofReal_ne_top, one_smul]
  · rw [integral_eq_lintegral_of_nonneg_ae (hnn.mono fun θ h => h i)
      (measurable_pi_apply i).aestronglyMeasurable, lintegral_dirichletMeasure_apply hα i,
      ENNReal.toReal_ofReal (div_nonneg (hα i).le hA.le), hsum]
    simp only [hα_def]
    ring
  · rw [hsecond i j, hsum]
    simp only [Ne.symm hij, ite_false, add_zero]
    simp only [hα_def]
    ring
  · have h2 : (fun θ : Fin (K + 1) → ℝ => θ k ^ 2) = fun θ => θ k * θ k := funext fun θ => sq _
    rw [h2, hsecond k k, hsum]
    simp only [ite_true]
    simp only [hα_def]
    ring
  · have h2 : ∀ k, ∫ θ, θ k ^ 2 ∂dirichletMeasure α =
        α k * (α k + 1) / ((∑ l, α l) * (∑ l, α l + 1)) := fun k => by
      have : (fun θ : Fin (K + 1) → ℝ => θ k ^ 2) = fun θ => θ k * θ k := funext fun θ => sq _
      rw [this, hsecond k k]
      simp only [ite_true]
    simp only [h2]
    rw [← Finset.sum_div, hsum]
    congr 1
    · simp only [hα_def]
      have : ∀ k, (lam + (m k : ℝ)) * (lam + m k + 1) =
          (m k : ℝ) ^ 2 + (m k : ℝ) * (2 * lam + 1) + (lam ^ 2 + lam) := fun k => by ring
      simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    · ring

end Domains.Biology.Ecology.ChaoLeeEstimator
