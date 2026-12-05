/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.NegativeBinomial

/-!
# Maximum likelihood for a negative binomial mean with known size

Let `k p`, `p ∈ s`, be counts with sum `S = ∑ p ∈ s, k p` over `N = #s` observations, and let
`θ > 0` be a known size. The negative binomial likelihood of a common mean `μ` is

`L(μ) = ∏ p ∈ s, NB(k p; θ, μ)`

with the mass function `ProbabilityTheory.negBinomialReal`. For `μ > 0` its logarithm is
`∑ p ∈ s, log (θ⁽ᵏ ᵖ⁾ / (k p)!)` plus the mean-dependent part

`S log (μ / (θ + μ)) + θ N log (θ / (θ + μ))`.

Over `μ ≥ 0` the likelihood is largest at the sample mean `S / N`, and there the mean-dependent
part is the profile log-likelihood

`S log ((S / N) / (θ + S / N)) + θ N log (θ / (θ + S / N))`,

the block term of the generalized likelihood-ratio statistic of Xing, Wu, Zhang and Chen for
negative binomial counts with block-constant means.

## Main definitions

* `nbLikelihood θ μ s k`: the likelihood `∏ p ∈ s, NB(k p; θ, μ)`.
* `nbBlockLogLik θ N S μ`: `S log (μ / (θ + μ)) + θ N log (θ / (θ + μ))`.
* `nbProfileLogLik θ N S`: `nbBlockLogLik θ N S (S / N)`.

## Main results

* `log_negBinomialReal_of_pos`: for `θ, μ > 0`,
  `log NB(k; θ, μ) = log (θ⁽ᵏ⁾ / k!) + θ log (θ / (θ + μ)) + k log (μ / (θ + μ))`.
* `log_nbLikelihood`: the log-likelihood is the `μ`-free sum plus `nbBlockLogLik`.
* `nbBlockLogLik_le_nbProfileLogLik`: the profile bounds the mean-dependent part.
* `log_nbLikelihood_mean`: the log-likelihood at the sample mean.
* `nbLikelihood_le_mean`, `isMaxOn_nbLikelihood_mean`: the sample mean maximizes the
  likelihood over `μ ≥ 0`.
* `nbProfileLogLik_add_le`: pooling two blocks under one mean does not raise the profile.

## References

* H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, *Deciphering hierarchical organization of
  topologically associated domains through change-point testing*, BMC Bioinformatics 22 (2021),
  183, Methods, "Generalized likelihood-ratio test for change-points", display of `GLR_{NB,m}`.
-/

@[expose] public section

open Real Finset Polynomial
open scoped Nat

namespace MathlibExt.Probability.Statistics.NegativeBinomialMeanMLE

open ProbabilityTheory

variable {α : Type*}

/-- **Negative binomial likelihood of a common mean.** For a size `θ`, a mean `μ`, a finite set
of observations `s` and counts `k`, `nbLikelihood θ μ s k = ∏ p ∈ s, NB(k p; θ, μ)` with the mass
function `negBinomialReal`. The empty product is `1`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", independent counts `NB(μ_k, r)`. -/
noncomputable def nbLikelihood (θ μ : ℝ) (s : Finset α) (k : α → ℕ) : ℝ :=
  ∏ p ∈ s, negBinomialReal θ μ (k p)

/-- **Mean-dependent part of a negative binomial block log-likelihood.** For a size `θ`, a block
of `N` counts with sum `S` and a mean `μ`,
`nbBlockLogLik θ N S μ = S log (μ / (θ + μ)) + θ N log (θ / (θ + μ))`, with `log 0 = 0` and
division by `0` read as `0`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", block terms of `GLR_{NB,m}`. -/
noncomputable def nbBlockLogLik (θ N S μ : ℝ) : ℝ :=
  S * log (μ / (θ + μ)) + θ * N * log (θ / (θ + μ))

/-- **Profile negative binomial log-likelihood of a block.** For a size `θ` and a block of `N`
counts with sum `S`, `nbProfileLogLik θ N S = nbBlockLogLik θ N S (S / N)`, that is
`S log ((S / N) / (θ + S / N)) + θ N log (θ / (θ + S / N))`, with `log 0 = 0` and division by
`0` read as `0`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", block terms of `GLR_{NB,m}`. -/
noncomputable def nbProfileLogLik (θ N S : ℝ) : ℝ :=
  nbBlockLogLik θ N S (S / N)

/-- **Log of the negative binomial mass function.** For a size `θ > 0`, a mean `μ > 0` and a
count `k`, `log NB(k; θ, μ) = log (θ⁽ᵏ⁾ / k!) + θ log (θ / (θ + μ)) + k log (μ / (θ + μ))`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", display of `GLR_{NB,m}`. -/
theorem log_negBinomialReal_of_pos {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 < μ) (k : ℕ) :
    log (negBinomialReal θ μ k) =
      log ((ascPochhammer ℝ k).eval θ / k !) + θ * log (θ / (θ + μ)) +
        k * log (μ / (θ + μ)) := by
  have hpos : 0 < θ + μ := by linarith
  have hA : 0 < (ascPochhammer ℝ k).eval θ / k ! := by
    have := ascPochhammer_pos k θ hθ
    positivity
  have hp : 0 < θ / (θ + μ) := div_pos hθ hpos
  have hq : 0 < μ / (θ + μ) := div_pos hμ hpos
  unfold negBinomialReal
  rw [log_mul (by positivity) (by positivity), log_mul hA.ne' (by positivity), log_rpow hp,
    log_pow]

/-- **Log-likelihood of a common negative binomial mean.** For a size `θ > 0`, a mean `μ > 0`
and counts `k` on a finite set `s` with sum `S` and `N = #s` elements,
`log L(μ) = ∑ p ∈ s, log (θ⁽ᵏ ᵖ⁾ / (k p)!) + nbBlockLogLik θ N S μ`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", display of `GLR_{NB,m}`. -/
theorem log_nbLikelihood {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 < μ) (s : Finset α) (k : α → ℕ) :
    log (nbLikelihood θ μ s k) =
      ∑ p ∈ s, log ((ascPochhammer ℝ (k p)).eval θ / (k p)!) +
        nbBlockLogLik θ s.card (∑ p ∈ s, (k p : ℝ)) μ := by
  unfold nbLikelihood nbBlockLogLik
  rw [log_prod fun p _ => (negBinomialReal_pos hθ hμ (k p)).ne']
  simp only [log_negBinomialReal_of_pos hθ hμ, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_const, nsmul_eq_mul]
  ring

/-- **The profile bounds the mean-dependent part.** For a size `θ > 0`, a block of `N > 0`
counts with sum `S ≥ 0` and every mean `μ > 0`,
`nbBlockLogLik θ N S μ ≤ nbProfileLogLik θ N S`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", block terms of `GLR_{NB,m}`. -/
theorem nbBlockLogLik_le_nbProfileLogLik {θ N S μ : ℝ} (hθ : 0 < θ) (hN : 0 < N) (hS : 0 ≤ S)
    (hμ : 0 < μ) : nbBlockLogLik θ N S μ ≤ nbProfileLogLik θ N S := by
  unfold nbProfileLogLik nbBlockLogLik
  rcases hS.eq_or_lt with h | h
  · subst h
    have hl : log (θ / (θ + μ)) ≤ 0 :=
      log_nonpos (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
    have hm := mul_nonpos_of_nonneg_of_nonpos (mul_pos hθ hN).le hl
    rw [zero_div, add_zero, div_self hθ.ne', log_one]
    linarith
  · set m := S / N with hm
    have hm0 : 0 < m := div_pos h hN
    have hSm : S = N * m := by rw [hm]; field_simp
    have hθμ : θ + μ ≠ 0 := by positivity
    have hθm : θ + m ≠ 0 := by positivity
    have h1 : log (μ / (θ + μ)) - log (m / (θ + m)) ≤ μ / (θ + μ) / (m / (θ + m)) - 1 := by
      rw [← log_div (by positivity) (by positivity)]
      exact log_le_sub_one_of_pos (by positivity)
    have h2 : log (θ / (θ + μ)) - log (θ / (θ + m)) ≤ θ / (θ + μ) / (θ / (θ + m)) - 1 := by
      rw [← log_div (by positivity) (by positivity)]
      exact log_le_sub_one_of_pos (by positivity)
    have key : S * (μ / (θ + μ) / (m / (θ + m)) - 1) +
        θ * N * (θ / (θ + μ) / (θ / (θ + m)) - 1) = 0 := by
      rw [hSm]
      field_simp
      ring
    have e : S * log (μ / (θ + μ)) + θ * N * log (θ / (θ + μ)) -
        (S * log (m / (θ + m)) + θ * N * log (θ / (θ + m))) =
        S * (log (μ / (θ + μ)) - log (m / (θ + m))) +
          θ * N * (log (θ / (θ + μ)) - log (θ / (θ + m))) := by ring
    have i1 := mul_le_mul_of_nonneg_left h1 hS
    have i2 := mul_le_mul_of_nonneg_left h2 (mul_pos hθ hN).le
    linarith

/-- **Log-likelihood at the sample mean.** For a size `θ > 0` and counts `k` on a finite set
`s` with sum `S` and `N = #s` elements,
`log L(S / N) = ∑ p ∈ s, log (θ⁽ᵏ ᵖ⁾ / (k p)!) + nbProfileLogLik θ N S`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", display of `GLR_{NB,m}`. -/
theorem log_nbLikelihood_mean {θ : ℝ} (hθ : 0 < θ) (s : Finset α) (k : α → ℕ) :
    log (nbLikelihood θ ((∑ p ∈ s, (k p : ℝ)) / s.card) s k) =
      ∑ p ∈ s, log ((ascPochhammer ℝ (k p)).eval θ / (k p)!) +
        nbProfileLogLik θ s.card (∑ p ∈ s, (k p : ℝ)) := by
  have h0 : (0 : ℝ) ≤ ∑ p ∈ s, (k p : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rcases h0.eq_or_lt with h | h
  · have hk : ∀ p ∈ s, k p = 0 := by
      intro p hp
      have := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => Nat.cast_nonneg (k q)).mp h.symm p hp
      exact_mod_cast this
    rw [← h, zero_div]
    have h1 : nbLikelihood θ 0 s k = 1 := by
      unfold nbLikelihood
      exact Finset.prod_eq_one fun p hp => by simp [negBinomialReal_mean_zero hθ, hk p hp]
    have h2 : ∑ p ∈ s, log ((ascPochhammer ℝ (k p)).eval θ / (k p)!) = 0 :=
      Finset.sum_eq_zero fun p hp => by simp [hk p hp]
    rw [h1, h2, log_one]
    simp [nbProfileLogLik, nbBlockLogLik, div_self hθ.ne']
  · have hN : 0 < (s.card : ℝ) := by
      rcases s.eq_empty_or_nonempty with he | hne
      · simp [he] at h
      · exact_mod_cast hne.card_pos
    rw [log_nbLikelihood hθ (div_pos h hN)]
    rfl

/-- **The likelihood at the sample mean is positive.** For a size `θ > 0` and counts `k` on a
finite set `s` with sum `S` and `N = #s` elements, `0 < L(S / N)`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", display of `GLR_{NB,m}`. -/
theorem nbLikelihood_mean_pos {θ : ℝ} (hθ : 0 < θ) (s : Finset α) (k : α → ℕ) :
    0 < nbLikelihood θ ((∑ p ∈ s, (k p : ℝ)) / s.card) s k := by
  have h0 : (0 : ℝ) ≤ ∑ p ∈ s, (k p : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold nbLikelihood
  refine Finset.prod_pos fun p hp => ?_
  rcases h0.eq_or_lt with h | h
  · have hk : k p = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => Nat.cast_nonneg (k q)).mp h.symm p hp
      exact_mod_cast this
    rw [← h, zero_div, negBinomialReal_mean_zero hθ, hk]
    simp
  · have hN : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨p, hp⟩
    exact negBinomialReal_pos hθ (div_pos h hN) _

/-- **The sample mean maximizes the negative binomial likelihood.** For a size `θ > 0`, counts
`k` on a finite set `s` with sum `S` and `N = #s` elements, and every mean `μ ≥ 0`,
`L(μ) ≤ L(S / N)`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", display of `GLR_{NB,m}`. -/
theorem nbLikelihood_le_mean {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) (s : Finset α) (k : α → ℕ) :
    nbLikelihood θ μ s k ≤ nbLikelihood θ ((∑ p ∈ s, (k p : ℝ)) / s.card) s k := by
  have hpos := nbLikelihood_mean_pos hθ s k
  rcases hμ.eq_or_lt with h | h
  · subst h
    by_cases hk : ∃ p ∈ s, k p ≠ 0
    · obtain ⟨p, hp, hkp⟩ := hk
      have : nbLikelihood θ 0 s k = 0 := by
        unfold nbLikelihood
        exact Finset.prod_eq_zero hp (by simp [negBinomialReal_mean_zero hθ, hkp])
      rw [this]
      exact hpos.le
    · have hk' : ∀ p ∈ s, k p = 0 := fun p hp => by
        by_contra hne
        exact hk ⟨p, hp, hne⟩
      have : (∑ p ∈ s, (k p : ℝ)) = 0 := Finset.sum_eq_zero fun p hp => by simp [hk' p hp]
      rw [this, zero_div]
  · rcases s.eq_empty_or_nonempty with he | hne
    · subst he
      simp [nbLikelihood]
    have hN : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
    have hL : 0 < nbLikelihood θ μ s k :=
      Finset.prod_pos fun p _ => negBinomialReal_pos hθ h (k p)
    rw [← log_le_log_iff hL hpos, log_nbLikelihood hθ h, log_nbLikelihood_mean hθ]
    have hS : (0 : ℝ) ≤ ∑ p ∈ s, (k p : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have := nbBlockLogLik_le_nbProfileLogLik hθ hN hS h
    linarith

/-- **The sample mean is a maximum likelihood estimate.** For a size `θ > 0` and counts `k` on a
finite set `s` with sum `S` and `N = #s` elements, the likelihood `μ ↦ L(μ)` attains its maximum
over `μ ≥ 0` at `S / N`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", display of `GLR_{NB,m}`. -/
theorem isMaxOn_nbLikelihood_mean {θ : ℝ} (hθ : 0 < θ) (s : Finset α) (k : α → ℕ) :
    IsMaxOn (fun μ => nbLikelihood θ μ s k) (Set.Ici 0) ((∑ p ∈ s, (k p : ℝ)) / s.card) :=
  isMaxOn_iff.mpr fun _ hμ => nbLikelihood_le_mean hθ hμ s k

/-- **Additivity of the block log-likelihood at a common mean.** For every size `θ`, mean `μ`,
sizes `N₁, N₂` and sums `S₁, S₂`,
`nbBlockLogLik θ (N₁ + N₂) (S₁ + S₂) μ = nbBlockLogLik θ N₁ S₁ μ + nbBlockLogLik θ N₂ S₂ μ`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", block terms of `GLR_{NB,m}`. -/
theorem nbBlockLogLik_add (θ N₁ N₂ S₁ S₂ μ : ℝ) :
    nbBlockLogLik θ (N₁ + N₂) (S₁ + S₂) μ = nbBlockLogLik θ N₁ S₁ μ + nbBlockLogLik θ N₂ S₂ μ := by
  unfold nbBlockLogLik
  ring

/-- **Pooling two blocks does not raise the profile log-likelihood.** For a size `θ > 0`, block
sizes `N₁, N₂ > 0` and block sums `S₁, S₂ ≥ 0`,
`nbProfileLogLik θ (N₁ + N₂) (S₁ + S₂) ≤ nbProfileLogLik θ N₁ S₁ + nbProfileLogLik θ N₂ S₂`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", display of `GLR_{NB,m}`. -/
theorem nbProfileLogLik_add_le {θ N₁ N₂ S₁ S₂ : ℝ} (hθ : 0 < θ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂) :
    nbProfileLogLik θ (N₁ + N₂) (S₁ + S₂) ≤
      nbProfileLogLik θ N₁ S₁ + nbProfileLogLik θ N₂ S₂ := by
  rcases (add_nonneg hS₁ hS₂).eq_or_lt with h | h
  · have h1 : S₁ = 0 := by linarith
    have h2 : S₂ = 0 := by linarith
    subst h1 h2
    simp [nbProfileLogLik, nbBlockLogLik, div_self hθ.ne']
  · have hμ : 0 < (S₁ + S₂) / (N₁ + N₂) := div_pos h (by linarith)
    have i1 := nbBlockLogLik_le_nbProfileLogLik hθ hN₁ hS₁ hμ
    have i2 := nbBlockLogLik_le_nbProfileLogLik hθ hN₂ hS₂ hμ
    have e := nbBlockLogLik_add θ N₁ N₂ S₁ S₂ ((S₁ + S₂) / (N₁ + N₂))
    unfold nbProfileLogLik at *
    linarith

end MathlibExt.Probability.Statistics.NegativeBinomialMeanMLE
