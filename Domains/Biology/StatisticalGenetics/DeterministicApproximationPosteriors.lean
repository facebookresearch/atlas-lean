/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.RareVariantGlobalBayesFactor
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Basic.NNReal.Basic
import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Powerset
public import MathlibExt.Probability.Statistics.Bayesian.FinitePosterior
public import MathlibExt.Probability.Statistics.Bayesian.TruncatedEventMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic approximation of posteriors for multi-SNP association

A configuration is a subset of the SNPs `Fin p`. The inputs are the annotation log odds and the
nonnegative marginal likelihoods at the observed phenotype and genotypes, after integration of
regression parameters. No likelihood integration or estimation of enrichment parameters is needed
for the finite model-space calculations. Appendix B's bounds for successive *actual* stratum
weights are approximations: the combinatorial multipliers can be bounded exactly, but replacing
class-average prior ratios by the mean odds is not an identity. The event error bounds here are
instead in terms of actual omitted weight and the correction used in the approximate denominator.
-/

@[expose] public section

namespace StatisticalGenetics.DAP

open Finset MathlibExt.Probability.Statistics.Bayesian
open scoped NNReal

/-- For `p` SNPs and `q` real annotations, the prior log odds at SNP `i` are the intercept plus
 the sum of the products of enrichment coefficients and that SNP's annotation values.
Sources: Wen, Lee, Luca and Pique-Regi (2016), Eq. 2, https://doi.org/10.1016/j.ajhg.2016.03.029. -/
noncomputable def annotationLogOdds {p q : ℕ} (intercept : ℝ) (α : Fin q → ℝ)
    (d : Fin p → Fin q → ℝ) (i : Fin p) : ℝ := intercept + ∑ k, α k * d i k

/-- For finite SNPs with independent inclusion indicators of log odds `η i`, the probability of
 exactly the subset `g` is the product of its SNP odds divided by `∏ i, (1 + exp (η i))`.
Sources: Wen, Lee, Luca and Pique-Regi (2016), Eq. 2 and Appendix C,
https://doi.org/10.1016/j.ajhg.2016.03.029. -/
noncomputable def configurationPrior {p : ℕ} (η : Fin p → ℝ) (g : Finset (Fin p)) : ℝ :=
  (∏ i ∈ g, Real.exp (η i)) / ∏ i, (1 + Real.exp (η i))

/-- At any finite locus, the configuration prior for real log odds `η` agrees with the independent
 Bernoulli subset prior at inclusion probabilities `exp(η i)/(1+exp(η i))`, for every subset.
Sources: Wen, Lee, Luca and Pique-Regi (2016), Eq. 2 and Appendix C,
https://doi.org/10.1016/j.ajhg.2016.03.029; Liang and Xiong (2013), Methods, “Priors”,
https://doi.org/10.1371/journal.pone.0069633. -/
theorem configurationPrior_eq_independent {p : ℕ} (η : Fin p → ℝ) (g : Finset (Fin p)) :
    configurationPrior η g = WantedExt.Biology.RareVariantGlobalBayesFactorWanted.modelWeight p
      (fun i => Real.exp (η i) / (1 + Real.exp (η i))) g := by
  unfold configurationPrior WantedExt.Biology.RareVariantGlobalBayesFactorWanted.modelWeight
  rw [← prod_ite_mem_eq g (fun i => Real.exp (η i)), ← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ g
  · simp [h]
  · simp only [ite_eq_right h]
    have hd : 0 < 1 + Real.exp (η i) := by positivity
    field_simp [hd.ne']
    ring

/-- For any finite locus and real SNP log odds, the independent configuration priors sum to one,
 including for the empty locus.
Sources: Derived from Wen, Lee, Luca and Pique-Regi (2016), Eq. 2 and Appendix C,
https://doi.org/10.1016/j.ajhg.2016.03.029. -/
theorem sum_configurationPrior {p : ℕ} (η : Fin p → ℝ) : ∑ g, configurationPrior η g = 1 := by
  have hn : 0 < ∏ i, (1 + Real.exp (η i)) := prod_pos fun i _ => by positivity
  have h := prod_one_add (f := fun i => Real.exp (η i)) (univ : Finset (Fin p))
  rw [powerset_univ] at h
  simp only [configurationPrior, ← sum_div, ← h, div_self hn.ne']

/-- For a locus with SNP log odds `η` and nonnegative marginal likelihoods `L`, the weight of a
 configuration `g` is its prior times its Bayes factor `L(g)/L(∅)`. A zero null likelihood gives
 zero by convention; a posterior interpretation requires positive null likelihood.
Sources: Wen, Lee, Luca and Pique-Regi (2016), Eq. 3, https://doi.org/10.1016/j.ajhg.2016.03.029. -/
noncomputable def modelWeight {p : ℕ} (η : Fin p → ℝ) (L : Finset (Fin p) → ℝ≥0)
    (g : Finset (Fin p)) : ℝ := configurationPrior η g * (L g / (L ∅ : ℝ))

private theorem weight_nonneg {p : ℕ} (η : Fin p → ℝ) (L : Finset (Fin p) → ℝ≥0)
    (g : Finset (Fin p)) : 0 ≤ modelWeight η L g := by
  unfold modelWeight configurationPrior
  positivity

private theorem retained_pos {p : ℕ} (η : Fin p → ℝ) {L : Finset (Fin p) → ℝ≥0}
    (hL : L ∅ ≠ 0) {S : Finset (Finset (Fin p))} (hS : ∅ ∈ S) :
    0 < ∑ g ∈ S, modelWeight η L g := by
  have hn : (L ∅ : ℝ) ≠ 0 := by exact_mod_cast hL
  have hnull : 0 < modelWeight η L ∅ := by
    simp only [modelWeight, div_self hn, mul_one, configurationPrior, prod_empty]
    positivity
  exact hnull.trans_le (single_le_sum (fun g _ => weight_nonneg η L g) hS)

/-- With real SNP log odds, nonnegative configuration likelihoods, and nonzero null likelihood,
 the ordinary finite Bayes posterior equals the prior-times-Bayes-factor weight divided by its
 sum over every configuration; the normalized weights sum to one.
Sources: Wen, Lee, Luca and Pique-Regi (2016), Eq. 3, https://doi.org/10.1016/j.ajhg.2016.03.029. -/
theorem modelPosterior_normalization {p : ℕ} (η : Fin p → ℝ) (L : Finset (Fin p) → ℝ≥0)
    (hL : L ∅ ≠ 0) :
    (∀ g, finitePosterior (configurationPrior η) (fun h => (L h : ℝ)) g =
      modelWeight η L g / ∑ h, modelWeight η L h) ∧
      (∑ g, modelWeight η L g / ∑ h, modelWeight η L h) = 1 := by
  have hn : (L ∅ : ℝ) ≠ 0 := by exact_mod_cast hL
  constructor
  · intro g
    simp only [modelWeight, ← mul_div_assoc, ← sum_div, finitePosterior, finiteEvidence,
      div_div_div_cancel_right₀ hn]
  · rw [← sum_div, div_self (retained_pos η hL (mem_univ ∅)).ne']

/-- The evidence from configurations of size `s` is the sum of prior-times-Bayes-factor weights
 over the `s`-element subsets of a locus. It vanishes for `s > p`.
Sources: Wen, Lee, Luca and Pique-Regi (2016), “Adaptive DAP Algorithm”,
https://doi.org/10.1016/j.ajhg.2016.03.029. -/
noncomputable def stratumEvidence {p : ℕ} (η : Fin p → ℝ) (L : Finset (Fin p) → ℝ≥0)
    (s : ℕ) : ℝ := ∑ g ∈ (univ : Finset (Fin p)).powersetCard s, modelWeight η L g

/-- At any finite locus with real SNP log odds and nonnegative configuration likelihoods,
 the full evidence is the sum of all size strata, from zero through the number of SNPs.
Sources: Wen, Lee, Luca and Pique-Regi (2016), Eqs. 3–4 and “Adaptive DAP Algorithm”,
https://doi.org/10.1016/j.ajhg.2016.03.029. -/
theorem sum_modelWeight_eq_sum_strata {p : ℕ} (η : Fin p → ℝ) (L : Finset (Fin p) → ℝ≥0) :
    (∑ g, modelWeight η L g) = ∑ s ∈ range (p + 1), stratumEvidence η L s := by
  simpa [stratumEvidence] using sum_powerset (univ : Finset (Fin p)) (modelWeight η L)

/-- For finite SNPs and nonnegative marginal likelihoods of nonzero null likelihood, the DAP-1
 PIP of SNP `i` (renormalizing on the null and all singletons) differs from its exact marginal
 by at most the posterior probability of configurations with more than one SNP.
Sources: Derived here from Wen, Lee, Luca and Pique-Regi (2016), Eq. 3 and Appendix C, Eq. C1,
https://doi.org/10.1016/j.ajhg.2016.03.029. -/
theorem dapOne_pip_error {p : ℕ} (η : Fin p → ℝ) (L : Finset (Fin p) → ℝ≥0) (hL : L ∅ ≠ 0)
    (i : Fin p) :
    let S := univ.filter fun g : Finset (Fin p) => g.card ≤ 1
    let E := univ.filter fun g : Finset (Fin p) => i ∈ g
    let w := modelWeight η L
    |truncatedEventMass w S E 0 - (∑ g ∈ E, w g) / ∑ g, w g| ≤ (∑ g ∈ Sᶜ, w g) / ∑ g, w g := by
  intro S E w
  have ha := retained_pos η hL (S := S) (by simp [S])
  have hb : 0 ≤ (∑ g ∈ Sᶜ, modelWeight η L g) / ∑ g, modelWeight η L g :=
    div_nonneg (sum_nonneg fun g _ => weight_nonneg η L g)
      (sum_nonneg fun g _ => weight_nonneg η L g)
  simpa only [zero_div, max_eq_left hb] using
    abs_truncatedEventMass_sub_le (weight_nonneg η L) S E ha (le_refl (0 : ℝ))

/-- For `m ≤ K ≤ s < p`, the Appendix B multiplier for models containing exactly `m` of the `K`
 signals lies between the multipliers for `m=0` and `m=K`. Subtractions are real. The result is
 about the combinatorial multiplier, not a bound on the actual consecutive evidence ratio.
Sources: Wen, Lee, Luca and Pique-Regi (2016), Appendix B, Eqs. B1–B4,
https://doi.org/10.1016/j.ajhg.2016.03.029. -/
theorem classMultiplier_bounds {m K s p : ℕ} (hm : m ≤ K) (hK : K ≤ s) (hs : s < p) :
    ((p : ℝ) - s - K) / (s + 1 : ℝ) ≤ ((p : ℝ) - K + m - s) / ((s : ℝ) + 1 - m) ∧
    ((p : ℝ) - K + m - s) / ((s : ℝ) + 1 - m) ≤ ((p : ℝ) - s) / ((s : ℝ) - K + 1) := by
  have hm' : (m : ℝ) ≤ K := by exact_mod_cast hm
  have hK' : (K : ℝ) ≤ s := by exact_mod_cast hK
  have hs' : (s : ℝ) < p := by exact_mod_cast hs
  have hd₀ : 0 < (s : ℝ) + 1 := by positivity
  have hd₁ : 0 < (s : ℝ) + 1 - m := by linarith
  have hd₂ : 0 < (s : ℝ) - K + 1 := by linarith
  have hp : 0 ≤ (p : ℝ) + 1 - K := by linarith
  constructor
  · apply (div_le_div_iff₀ hd₀ hd₁).2
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hp]
  · apply (div_le_div_iff₀ hd₁ hd₂).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') hp]

/-- Given `K ≤ s < p`, nonnegative mean odds `ω` and nonnegative size-`s` class masses `a m`
 for `m = 0,…,K`, assume impossible classes have zero mass: `a m = 0` when `s-m > p-K`.
 Carry each class to the next size by its combinatorial multiplier times `ω`. Its estimated total
 is nonnegative and lies between the two Appendix B endpoints times
 `ω` times the input total. This bounds the stated saturated-model estimate, not the actual
 next stratum without those modeling approximations.
Sources: Wen, Lee, Luca and Pique-Regi (2016), Appendix B, Eqs. B1–B3,
https://doi.org/10.1016/j.ajhg.2016.03.029; exact inequality for the estimator derived here. -/
theorem saturatedEstimate_bounds {K s p : ℕ} (hK : K ≤ s) (hs : s < p) (ω : ℝ≥0)
    (a : Fin (K + 1) → ℝ≥0) (hsupport : ∀ m, p - K < s - m.val → a m = 0) :
    let c := ∑ m, (a m : ℝ)
    let next := ∑ m : Fin (K + 1),
      (((p : ℝ) - K + m.val - s) / ((s : ℝ) + 1 - m.val) * ω) * a m
    0 ≤ next ∧ ((p : ℝ) - s - K) / ((s : ℝ) + 1) * ω * c ≤ next ∧
      next ≤ ((p : ℝ) - s) / ((s : ℝ) - K + 1) * ω * c := by
  dsimp only
  simp only [mul_sum]
  refine ⟨sum_nonneg ?_, ?_, ?_⟩
  · intro m _
    by_cases h : p - K < s - m.val
    · simp [hsupport m h]
    · have hm : m.val ≤ K := Nat.le_of_lt_succ m.isLt
      have hn : s + K ≤ p + m.val := by omega
      have hn' : (s : ℝ) + K ≤ p + m.val := by exact_mod_cast hn
      have hd : (m.val : ℝ) ≤ s := by exact_mod_cast hm.trans hK
      exact mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith)) ω.coe_nonneg)
        (a m).coe_nonneg
  · apply sum_le_sum
    intro m _
    have hb := (classMultiplier_bounds (Nat.le_of_lt_succ m.isLt) hK hs).1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb ω.coe_nonneg) (a m).coe_nonneg
  · apply sum_le_sum
    intro m _
    have hb := (classMultiplier_bounds (Nat.le_of_lt_succ m.isLt) hK hs).2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb ω.coe_nonneg) (a m).coe_nonneg

/-- With supplied nonnegative configuration likelihoods, the conditional screen for adding SNP
 `i` to `g` is its expanded-model likelihood divided by the sum over all SNPs outside `g`.
 It is zero for `i ∈ g` or a zero denominator. For positive null likelihood this is Eq. A1:
 the common null divisor cancels. The screen uses equal prior chances for the one addition.
Sources: Wen, Lee, Luca and Pique-Regi (2016), Appendix A, Eq. A1,
https://doi.org/10.1016/j.ajhg.2016.03.029. -/
noncomputable def conditionalScreen {p : ℕ} (L : Finset (Fin p) → ℝ≥0) (g : Finset (Fin p))
    (i : Fin p) : ℝ := if i ∈ g then 0 else (L (insert i g) : ℝ) / ∑ j ∈ gᶜ, (L (insert j g) : ℝ)

/-- For a finite SNP locus and a priority pool, the stratum examined at size `s` is the set of
 all `s`-subsets of the locus for `s ≤ 1`, and all `s`-subsets of the pool otherwise.
Sources: Wen, Lee, Luca and Pique-Regi (2016), “Adaptive DAP Algorithm”,
https://doi.org/10.1016/j.ajhg.2016.03.029. -/
def candidates {p : ℕ} (s : ℕ) (pool : Finset (Fin p)) : Finset (Finset (Fin p)) :=
  (if s ≤ 1 then univ else pool).powersetCard s

/-- Starting with the empty pool, at stage `s+1` take a maximum-weight explored size-`s` model
 (ties fixed by choice) and add all SNPs outside it with conditional probability at least `λ`.
 The previous pool is retained if there were no candidates. Null and singleton candidates are
 exhaustive; higher strata enumerate the current pool. Inputs are log odds and marginal
 likelihoods at a finite locus, and a real screen threshold.
Sources: Wen, Lee, Luca and Pique-Regi (2016), Appendix A, Eq. A1 and the following paragraph,
https://doi.org/10.1016/j.ajhg.2016.03.029. -/
noncomputable def priorityPool {p : ℕ} (η : Fin p → ℝ) (L : Finset (Fin p) → ℝ≥0)
    (threshold : ℝ) : ℕ → Finset (Fin p)
  | 0 => ∅
  | s + 1 =>
    let old := priorityPool η L threshold s
    let prev := candidates s old
    if h : prev.Nonempty then
      let best := (prev.exists_max_image (modelWeight η L) h).choose
      old ∪ bestᶜ.filter (fun i => threshold ≤ conditionalScreen L best i)
    else old

/-- For real SNP log odds and nonnegative likelihoods on the finite model space, size `s`
 contributes every `s`-subset of the stage-`s` priority pool at threshold `λ`, except that
 the null and all singletons are always explored, independently of screening.
Sources: Wen, Lee, Luca and Pique-Regi (2016), “Adaptive DAP Algorithm” and Appendix A,
https://doi.org/10.1016/j.ajhg.2016.03.029. -/
noncomputable def exploredStratum {p : ℕ} (η : Fin p → ℝ) (L : Finset (Fin p) → ℝ≥0)
    (threshold : ℝ) (s : ℕ) : Finset (Finset (Fin p)) := candidates s (priorityPool η L threshold s)

/-- The null and singleton strata are exhaustive at any finite locus, for any SNP log odds,
 nonnegative marginal likelihoods, and screen threshold, even if the threshold exceeds one.
Sources: Wen, Lee, Luca and Pique-Regi (2016), “Adaptive DAP Algorithm”,
https://doi.org/10.1016/j.ajhg.2016.03.029. -/
theorem exploredStratum_of_le_one {p s : ℕ} (η : Fin p → ℝ) (L : Finset (Fin p) → ℝ≥0)
    (threshold : ℝ) (hs : s ≤ 1) :
    exploredStratum η L threshold s = (univ : Finset (Fin p)).powersetCard s := by
  simp [exploredStratum, candidates, hs]

open Classical in
/-- Given a finite locus of size `p`, mean odds `ω`, explored masses `c s` and optional log
 threshold `κ`, stop at the first `t ∈ {1,…,p}` with `c t ≤ (p-t+1) ω c (t-1)` and, when
 requested, `log₁₀(S_t/S_{t-1}) < κ`, where `S_t = ∑_{s≤t} c s`. Use `p` if none qualifies.
 For positive partial sums and positive `κ` this is the optional probabilistic criterion;
 elsewhere real division and log use Lean's total functions.
Sources: Wen, Lee, Luca and Pique-Regi (2016), Appendix B, Eq. B5 and optional criterion,
https://doi.org/10.1016/j.ajhg.2016.03.029. -/
noncomputable def stoppingSize (p : ℕ) (ω : ℝ) (c : ℕ → ℝ) (κ : Option ℝ) : ℕ :=
  let hits := (Icc 1 p).filter fun t => c t ≤ (p - t + 1 : ℕ) * ω * c (t - 1) ∧
    (match κ with
     | none => True
     | some k => Real.logb 10 ((∑ j ∈ range (t + 1), c j) / ∑ j ∈ range t, c j) < k)
  if h : hits.Nonempty then hits.min' h else p

/-- At a finite locus of size `p`, start at the last explored stratum `t` of mass `a`. Predict the
 mass `n` sizes later by starting at `a` and multiplying each preceding mass by
 `(p-s) ω / (s+1)` at size `s`. Beyond `p` the multiplier is zero (natural subtraction).
Sources: Wen, Lee, Luca and Pique-Regi (2016), Eq. 5 and Appendix B following Eq. B5,
https://doi.org/10.1016/j.ajhg.2016.03.029. -/
noncomputable def predictedMass (p t : ℕ) (ω a : ℝ) : ℕ → ℝ
  | 0 => a
  | n + 1 => ((p - (t + n) : ℕ) : ℝ) / ((t + n + 1 : ℕ) : ℝ) * ω * predictedMass p t ω a n

private theorem predicted_nonneg {p t : ℕ} {ω a : ℝ} (hω : 0 ≤ ω) (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ predictedMass p t ω a n := by
  induction n with
  | zero => exact ha
  | succ n ih => exact mul_nonneg (mul_nonneg (div_nonneg (by positivity) (by positivity)) hω) ih

/-- Given log odds, nonnegative marginal likelihoods, a screening threshold and optional
 log-increment threshold at a finite locus, adaptive DAP returns the explored models `Ω` up to
 the stopping size `t` and the estimated (not guaranteed) omitted weight `ε`. Here `ω` is the
 average SNP prior odds, zero on an empty locus; `ε` sums the predicted masses from `t+1` to `p`.
 The approximate normalizer is the sum of weights on `Ω` plus `ε`.
Sources: Wen, Lee, Luca and Pique-Regi (2016), Eqs. 4–5, Appendices A–B,
https://doi.org/10.1016/j.ajhg.2016.03.029. -/
noncomputable def adaptiveSearch {p : ℕ} (η : Fin p → ℝ) (L : Finset (Fin p) → ℝ≥0)
    (threshold : ℝ) (κ : Option ℝ) : Finset (Finset (Fin p)) × ℝ :=
  let ω := (∑ i, Real.exp (η i)) / p
  let strata := exploredStratum η L threshold
  let c := fun s => ∑ g ∈ strata s, modelWeight η L g
  let t := stoppingSize p ω c κ
  (univ.filter (fun g => g.card ≤ t ∧ g ∈ strata g.card),
    ∑ n ∈ range (p - t), predictedMass p t ω (c t) (n + 1))

/-- For a finite locus with log odds `η`, nonnegative likelihoods and positive null likelihood,
 let `(Ω, ε)` be the adaptive search at thresholds `λ` and optional `κ`. For any event `E` the
 error in its explored numerator divided by the corrected normalizer is at most the larger of
 the true omitted posterior mass and the estimated tail fraction of that normalizer.
 The error of the normalizer itself is exactly the estimated minus the actual omitted weight.
Sources: Derived here from Wen, Lee, Luca and Pique-Regi (2016), Eqs. 3–5 and Appendix B,
https://doi.org/10.1016/j.ajhg.2016.03.029. -/
theorem adaptive_error {p : ℕ} (η : Fin p → ℝ) (L : Finset (Fin p) → ℝ≥0) (hL : L ∅ ≠ 0)
    (threshold : ℝ) (κ : Option ℝ) (E : Finset (Finset (Fin p))) :
    let (S, r) := adaptiveSearch η L threshold κ
    let w := modelWeight η L
    ((∑ g ∈ S, w g) + r) - (∑ g, w g) = r - ∑ g ∈ Sᶜ, w g ∧
      |truncatedEventMass w S E r - (∑ g ∈ E, w g) / ∑ g, w g| ≤
        max ((∑ g ∈ Sᶜ, w g) / ∑ g, w g) (r / ((∑ g ∈ S, w g) + r)) := by
  let a := adaptiveSearch η L threshold κ
  let w := modelWeight η L
  have hn : ∅ ∈ a.1 := by
    dsimp only [a, adaptiveSearch]
    apply mem_filter.mpr
    exact ⟨mem_univ _, Nat.zero_le _, by simp [exploredStratum, candidates]⟩
  have hr : 0 ≤ a.2 := by
    dsimp only [a, adaptiveSearch]
    apply sum_nonneg
    intro n _
    apply predicted_nonneg
    · exact div_nonneg (sum_nonneg fun i _ => (Real.exp_pos (η i)).le) (Nat.cast_nonneg p)
    · exact sum_nonneg fun g _ => weight_nonneg η L g
  constructor
  · change ((∑ g ∈ a.1, w g) + a.2) - (∑ g, w g) = a.2 - ∑ g ∈ a.1ᶜ, w g
    rw [← sum_add_sum_compl a.1 w]
    ring
  · exact abs_truncatedEventMass_sub_le (weight_nonneg η L) a.1 E (retained_pos η hL hn) hr

/-- If no configurations are omitted by the adaptive search at a finite locus, its correction
 vanishes and the reported mass equals the exact mass for every event. This identity also
 holds at zero null likelihood under the zero-division convention. No assumption about
 saturation, screening accuracy, or the relative sizes of distinct Bayes factors is needed.
Sources: Derived here from Wen, Lee, Luca and Pique-Regi (2016), Eqs. 3–5 and Appendix B,
https://doi.org/10.1016/j.ajhg.2016.03.029. -/
theorem adaptive_exact_of_full {p : ℕ} (η : Fin p → ℝ) (L : Finset (Fin p) → ℝ≥0)
    (threshold : ℝ) (κ : Option ℝ) (hfull : (adaptiveSearch η L threshold κ).1 = univ)
    (E : Finset (Finset (Fin p))) :
    (adaptiveSearch η L threshold κ).2 = 0 ∧
      truncatedEventMass (modelWeight η L) (adaptiveSearch η L threshold κ).1 E
        (adaptiveSearch η L threshold κ).2 =
        (∑ g ∈ E, modelWeight η L g) / ∑ g, modelWeight η L g := by
  have hmem : (univ : Finset (Fin p)) ∈ (adaptiveSearch η L threshold κ).1 := by
    rw [hfull]
    exact mem_univ _
  have hle := (mem_filter.mp hmem).2.1
  simp only [card_univ, Fintype.card_fin] at hle
  have hz : (adaptiveSearch η L threshold κ).2 = 0 := by
    unfold adaptiveSearch
    dsimp only
    rw [Nat.sub_eq_zero_of_le hle]
    simp
  exact ⟨hz, by simp [hfull, hz, truncatedEventMass]⟩

private theorem positive_floor {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 < f i) : ∃ δ > 0, ∀ i ∈ S, δ ≤ f i := by
  obtain h | h := S.eq_empty_or_nonempty
  · subst S
    exact ⟨1, zero_lt_one, by simp⟩
  · obtain ⟨j, hj, hmin⟩ := S.exists_min_image f h
    exact ⟨f j, hf j hj, hmin⟩

private theorem full_strata_of_first_screen {p : ℕ} (η : Fin p → ℝ)
    (L : Finset (Fin p) → ℝ≥0) {cut : ℝ} (hcut : ∀ i, cut ≤ conditionalScreen L ∅ i) (s : ℕ) :
    exploredStratum η L cut s = (univ : Finset (Fin p)).powersetCard s := by
  have hpool : ∀ n, priorityPool η L cut (n + 1) = univ := by
    intro n
    induction n with
    | zero =>
      let prev := candidates 0 (∅ : Finset (Fin p))
      have hp : prev = {∅} := by simp [prev, candidates, powersetCard_zero]
      have hne : prev.Nonempty := hp ▸ singleton_nonempty _
      let best := (prev.exists_max_image (modelWeight η L) hne).choose
      have hb : best ∈ prev := (prev.exists_max_image (modelWeight η L) hne).choose_spec.1
      have hb₀ : best = ∅ := mem_singleton.mp (hp ▸ hb)
      rw [priorityPool]
      dsimp only
      split
      · change ∅ ∪ bestᶜ.filter (fun i => cut ≤ conditionalScreen L best i) = univ
        rw [hb₀]
        ext i
        simp [hcut i]
      · next h => exact (h hne).elim
    | succ n ih =>
      rw [priorityPool]
      dsimp only
      split
      · exact top_unique (ih.ge.trans subset_union_left)
      · exact ih
  cases s with
  | zero => exact exploredStratum_of_le_one η L cut (by decide)
  | succ n => simp [exploredStratum, candidates, hpool]

private theorem positive_stratum {p : ℕ} (η : Fin p → ℝ) (L : Finset (Fin p) → ℝ≥0)
    (hL : ∀ g, 0 < L g) {s : ℕ} (hs : s ≤ p) : 0 < stratumEvidence η L s := by
  apply Finset.sum_pos _ (powersetCard_nonempty.mpr (by simpa using hs))
  intro g _
  have hg : 0 < (L g : ℝ) := by exact_mod_cast hL g
  have h₀ : 0 < (L ∅ : ℝ) := by exact_mod_cast hL ∅
  unfold modelWeight configurationPrior
  exact mul_pos (div_pos (prod_pos fun i _ => Real.exp_pos _) (prod_pos fun i _ => by positivity))
    (div_pos hg h₀)

private theorem positive_gain {p : ℕ} (c : ℕ → ℝ) (hc : ∀ s ≤ p, 0 < c s) {t : ℕ}
    (ht : t ∈ Icc 1 p) :
    0 < Real.logb 10 ((∑ j ∈ range (t + 1), c j) / ∑ j ∈ range t, c j) := by
  obtain ⟨ht₀, htp⟩ := mem_Icc.mp ht
  have hbase : 0 < ∑ j ∈ range t, c j :=
    Finset.sum_pos (fun j hj => hc j ((mem_range.mp hj).le.trans htp)) ⟨0, mem_range.mpr ht₀⟩
  apply Real.logb_pos (by norm_num)
  rw [one_lt_div hbase, sum_range_succ]
  exact lt_add_of_pos_right _ (hc t htp)

private theorem stop_at_last {p : ℕ} (ω : ℝ) (c : ℕ → ℝ) (k : ℝ)
    (hk : ∀ t ∈ Icc 1 p, k ≤ Real.logb 10 ((∑ j ∈ range (t + 1), c j) / ∑ j ∈ range t, c j)) :
    stoppingSize p ω c (some k) = p := by
  unfold stoppingSize
  dsimp only
  split
  · next h =>
      obtain ⟨t, ht⟩ := h
      obtain ⟨htp, _, htlog⟩ := mem_filter.mp ht
      exact ((not_lt_of_ge (hk t htp)) htlog).elim
  · rfl

/-- Fix a finite locus, real SNP log odds and strictly positive marginal likelihoods for every
 configuration. There exists `δ > 0` such that, with the optional log criterion enabled, every
 screen and log threshold at most `δ` gives full coverage and zero tail correction. In particular
 this holds for all sufficiently small positive thresholds; `adaptive_exact_of_full` then gives
 exact event probabilities. The empty locus is included. Positivity matters: with two SNPs and
 likelihoods `(1,0,0,1)` for the null, two singletons, and pair, the first screen is zero for
 both SNPs, and the size-one partial sum has zero log increment. Positive thresholds can stop the
 search there, missing the positive-weight pair.
Sources: Wen, Lee, Luca and Pique-Regi (2016), “Adaptive DAP Algorithm”, Appendices A–B,
https://doi.org/10.1016/j.ajhg.2016.03.029; finite-threshold form and boundary derived here. -/
theorem adaptive_full_of_small_thresholds {p : ℕ} (η : Fin p → ℝ) (L : Finset (Fin p) → ℝ≥0)
    (hL : ∀ g, 0 < L g) : ∃ δ > 0, ∀ screen k : ℝ, screen ≤ δ → k ≤ δ →
      (adaptiveSearch η L screen (some k)).1 = univ ∧
      (adaptiveSearch η L screen (some k)).2 = 0 := by
  obtain ⟨u, hu, hscreen⟩ := positive_floor univ (conditionalScreen L ∅) (by
    intro i _
    simp only [conditionalScreen, notMem_empty, ite_false, compl_empty, insert_empty_eq]
    apply div_pos (by exact_mod_cast hL {i})
    exact Finset.sum_pos (fun j _ => by exact_mod_cast hL {j}) ⟨i, mem_univ _⟩)
  let c := stratumEvidence η L
  let gain := fun t => Real.logb 10 ((∑ j ∈ range (t + 1), c j) / ∑ j ∈ range t, c j)
  obtain ⟨v, hv, hgain⟩ := positive_floor (Icc 1 p) gain
    (fun _ ht => positive_gain c (fun _ hs => positive_stratum η L hL hs) ht)
  refine ⟨min u v, lt_min hu hv, ?_⟩
  intro screen k hsu hkv
  have hall := full_strata_of_first_screen η L (fun i => (hsu.trans (min_le_left _ _)).trans
    (hscreen i (mem_univ _)))
  have hc : (fun s => ∑ g ∈ exploredStratum η L screen s, modelWeight η L g) = c := by
    funext s
    simp only [hall, c, stratumEvidence]
  have ht := stop_at_last ((∑ i, Real.exp (η i)) / p) c k
    (fun t h => (hkv.trans (min_le_right _ _)).trans (hgain t h))
  simp only [adaptiveSearch, hc, ht, Nat.sub_self, range_zero, sum_empty, and_true]
  ext g
  simp [hall, show g.card ≤ p by simpa using g.card_le_univ]

end StatisticalGenetics.DAP
