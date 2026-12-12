/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.MLSupertree.Model
public import MathlibExt.Probability.HoeffdingBounded
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Likelihood risk and its concentration -/

open Finset Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

@[expose] public section

namespace Domains.Biology.Phylogenetics.MLSupertree

variable {S : Type} [Fintype S] [DecidableEq S]
variable [∀ A : Finset S, MeasurableSpace (Tree A)]
variable {g₀ : ℝ} {L : ℕ → Finset S} {k : ℕ}
variable (M : Model S g₀) (truth T : BoundedTree (univ : Finset S) g₀)

/-- Per-observation log density ratio, oriented as the truth minus the candidate.

Source: Ho and Dinh, [arXiv:2105.01723v1, §3, empirical risk](https://arxiv.org/abs/2105.01723v1). -/
noncomputable def Model.logRatio (A : Finset S) (y : Tree A) : ℝ :=
  M.logDensity truth A y - M.logDensity T A y

/-- Empirical risk: the average difference between the true and candidate log likelihoods.

Source: Ho and Dinh, [arXiv:2105.01723v1, §3](https://arxiv.org/abs/2105.01723v1). -/
noncomputable def Model.risk (y : Sample L k) : ℝ :=
  (1 / (k : ℝ)) * ∑ i, M.logRatio truth T (L i.val) (y i)

/-- The arithmetic average of the one-observation log density ratio integrals. Mathlib
uses a totalized real integral for each term. This is the expected empirical risk when
the ratios satisfy the boundedness condition of `integral_risk_eq_meanRisk`, or more
generally when the individual ratios are integrable.

Source: Ho and Dinh, [arXiv:2105.01723v1, §3](https://arxiv.org/abs/2105.01723v1). -/
noncomputable def Model.meanRisk (L : ℕ → Finset S) (k : ℕ) : ℝ :=
  (1 / (k : ℝ)) * ∑ i : Fin k, ∫ y, M.logRatio truth T (L i.val) y ∂M.law truth (L i.val)

/-- The empirical risk is the normalized difference of the two joint log likelihoods.

Source: Ho and Dinh, [arXiv:2105.01723v1, §3](https://arxiv.org/abs/2105.01723v1). -/
theorem risk_eq_logLikelihood_sub (y : Sample L k) :
    M.risk truth T y = (1 / (k : ℝ)) * (M.logLikelihood truth y - M.logLikelihood T y) := by
  simp [Model.risk, Model.logRatio, Model.logLikelihood, Finset.sum_sub_distrib]

/-- Empirical risk at any maximum likelihood supertree is nonpositive.

Source: Ho and Dinh, [arXiv:2105.01723v1, §3.3, proof of Theorem 1](https://arxiv.org/abs/2105.01723v1). -/
theorem risk_mle_nonpos (y : Sample L k) (hmle : M.IsMLE y T) : M.risk truth T y ≤ 0 := by
  rw [risk_eq_logLikelihood_sub]
  exact mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr (Nat.cast_nonneg _))
    (sub_nonpos.mpr (hmle truth))

private theorem measurable_logRatio (A : Finset S) : Measurable (M.logRatio truth T A) :=
  (M.measurable_density truth A).ennreal_toReal.log.sub
    (M.measurable_density T A).ennreal_toReal.log

private theorem ac_law (hpos : M.Positive) (A : Finset S) : M.law truth A ≪ M.law T A := by
  unfold Model.law
  exact (withDensity_absolutelyContinuous _ _).trans
    (withDensity_absolutelyContinuous' (M.measurable_density T A).aemeasurable
      (ae_of_all _ fun y => (hpos T A y).1.ne'))

private theorem ae_llr_eq_logRatio (hpos : M.Positive) (A : Finset S) :
    llr (M.law truth A) (M.law T A) =ᵐ[M.law truth A] M.logRatio truth T A := by
  let _ : SigmaFinite (M.base A) := M.sigmaFinite_base A
  have hbase : M.law truth A ≪ M.base A := withDensity_absolutelyContinuous _ _
  have h₁ := Measure.rnDeriv_withDensity_right (μ := M.law truth A) (ν := M.base A)
    (M.measurable_density T A).aemeasurable (ae_of_all _ fun y => (hpos T A y).1.ne')
    (ae_of_all _ fun y => (hpos T A y).2.ne)
  have h₂ := Measure.rnDeriv_withDensity (M.base A) (M.measurable_density truth A)
  filter_upwards [hbase.ae_le h₁, hbase.ae_le h₂] with y hy₁ hy₂
  change Real.log (((M.law truth A).rnDeriv
    ((M.base A).withDensity (M.density T A)) y).toReal) = _
  rw [hy₁]
  change Real.log (((M.density T A y)⁻¹ *
    ((M.base A).withDensity (M.density truth A)).rnDeriv (M.base A) y).toReal) = _
  rw [hy₂, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have ht := (ENNReal.toReal_pos (hpos truth A y).1.ne' (hpos truth A y).2.ne).ne'
  have hT := (ENNReal.toReal_pos (hpos T A y).1.ne' (hpos T A y).2.ne).ne'
  rw [Real.log_mul (inv_ne_zero hT) ht, Real.log_inv]
  unfold Model.logRatio Model.logDensity
  ring

/-- For positive finite densities, the expected log density ratio of one gene tree is the
real value of the KL divergence. For bounded log ratios this divergence is finite; both
sides of this equality use Mathlib's totalization without that boundedness condition.

Source: Ho and Dinh, [arXiv:2105.01723v1, §3, expected risk](https://arxiv.org/abs/2105.01723v1). -/
theorem integral_logRatio_eq_klDiv (hpos : M.Positive) (A : Finset S) :
    (∫ y, M.logRatio truth T A y ∂M.law truth A) = (klDiv (M.law truth A) (M.law T A)).toReal := by
  rw [toReal_klDiv_of_measure_eq (ac_law M truth T hpos A) (by simp)]
  exact integral_congr_ae (ae_llr_eq_logRatio M truth T hpos A).symm

/-- Bounded log density ratios have finite KL divergence under the true probability law.

Source: Ho and Dinh, [arXiv:2105.01723v1, §3–3.2](https://arxiv.org/abs/2105.01723v1).

Finiteness is derived here from absolute continuity and integrability of the bounded ratio. -/
theorem klDiv_ne_top_of_logRatio_bound (hpos : M.Positive) (A : Finset S) (B : ℝ)
    (hB : ∀ y, |M.logRatio truth T A y| ≤ B) : klDiv (M.law truth A) (M.law T A) ≠ ⊤ := by
  have hi : Integrable (M.logRatio truth T A) (M.law truth A) :=
    (integrable_const B).mono' (measurable_logRatio M truth T A).aestronglyMeasurable
      (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hB y)
  exact klDiv_ne_top (ac_law M truth T hpos A)
    (hi.congr (ae_llr_eq_logRatio M truth T hpos A).symm)

/-- At each candidate, `meanRisk` equals the average over the sampled leaf sets of
`klDiv.toReal` between the true and candidate gene-tree laws. It is the average of the
actual KL divergences when they are finite, as holds for bounded log ratios. Otherwise
this is an identity for the totalized quantities in `integral_logRatio_eq_klDiv`.

Source: Ho and Dinh, [arXiv:2105.01723v1, §3 and proof of Lemma 3.1](https://arxiv.org/abs/2105.01723v1). -/
theorem meanRisk_eq_average_kl (hpos : M.Positive) (L : ℕ → Finset S) (k : ℕ) :
    M.meanRisk truth T L k = (1 / (k : ℝ)) * ∑ i : Fin k,
      (klDiv (M.law truth (L i.val)) (M.law T (L i.val))).toReal := by
  simp only [Model.meanRisk, integral_logRatio_eq_klDiv M truth T hpos]

private theorem integral_logRatio_coord (i : Fin k) :
    (∫ y : Sample L k, M.logRatio truth T (L i.val) (y i) ∂M.sampleLaw truth L k) =
      ∫ y, M.logRatio truth T (L i.val) y ∂M.law truth (L i.val) := by
  have hp := measurePreserving_eval (fun j : Fin k => M.law truth (L j.val)) i
  rw [Model.sampleLaw, ← hp.map_eq,
    integral_map hp.measurable.aemeasurable (measurable_logRatio M truth T _).aestronglyMeasurable]

/-- When the one-gene log ratios are uniformly bounded on the sample, `meanRisk` is the
expectation of `risk` under the joint sampling law. Only the log ratios, not the separate
log densities, need to be bounded for this identity.

Source: Ho and Dinh, [arXiv:2105.01723v1, §3 and §3.2](https://arxiv.org/abs/2105.01723v1). -/
theorem integral_risk_eq_meanRisk (B : ℝ)
    (hB : ∀ i : Fin k, ∀ y : Tree (L i.val), |M.logRatio truth T (L i.val) y| ≤ B) :
    (∫ y : Sample L k, M.risk truth T y ∂M.sampleLaw truth L k) = M.meanRisk truth T L k := by
  let μ := M.sampleLaw truth L k
  let _ : IsProbabilityMeasure μ := by dsimp only [μ, Model.sampleLaw]; infer_instance
  let Z (i : Fin k) (y : Sample L k) := M.logRatio truth T (L i.val) (y i)
  have hi (i : Fin k) : Integrable (Z i) μ :=
    (integrable_const B).mono' ((measurable_logRatio M truth T (L i.val)).comp
      (measurable_pi_apply i)).aestronglyMeasurable
      (ae_of_all _ fun y => by simpa [Real.norm_eq_abs, Z] using hB i (y i))
  change (∫ y, (1 / (k : ℝ)) * ∑ i, Z i y ∂μ) = _
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  simp only [μ, Z, integral_logRatio_coord, Model.meanRisk]

/-- A bounded one-gene log ratio yields the usual fixed-candidate Hoeffding bound for
independent observations, without requiring their leaf sets or laws to be identical.

Source: Ho and Dinh, [arXiv:2105.01723v1, §3.2, proof of Lemma 3.4](https://arxiv.org/abs/2105.01723v1).

The denominator uses the squared interval width and the exponent is proportional to `k`
at a fixed deviation threshold. In particular at threshold `x / √k`, the exponent has no
extra `k` in its denominator, unlike the display in the preprint. -/
theorem risk_tail (a b : ℝ)
    (hbound : ∀ i : Fin k, ∀ y : Tree (L i.val), M.logRatio truth T (L i.val) y ∈ Set.Icc a b)
    {t : ℝ} (ht : 0 ≤ t) :
    (M.sampleLaw truth L k).real {y : Sample L k | t ≤ |M.risk truth T y - M.meanRisk truth T L k|}
      ≤ 2 * Real.exp (-2 * k * t ^ 2 / (b - a) ^ 2) := by
  let μ := M.sampleLaw truth L k
  let _ : IsProbabilityMeasure μ := by dsimp only [μ, Model.sampleLaw]; infer_instance
  let Z (i : Fin k) (y : Sample L k) := M.logRatio truth T (L i.val) (y i)
  have hm (i : Fin k) : Measurable (Z i) :=
    (measurable_logRatio M truth T _).comp (measurable_pi_apply i)
  have hi : iIndepFun Z μ := by
    dsimp only [Z, μ, Model.sampleLaw]
    exact iIndepFun_pi (fun i => (measurable_logRatio M truth T (L i.val)).aemeasurable)
  have hB (i : Fin k) : ∀ᵐ y ∂μ, Z i y ∈ Set.Icc a b := ae_of_all _ fun y => hbound i (y i)
  have hh := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le
    hi (fun i => (hm i).aemeasurable) hB ht
  simpa only [μ, Z, integral_logRatio_coord, Model.risk, Model.meanRisk] using hh

/-- On a uniform deviation event, the expected risk at a maximum likelihood supertree is
at most the deviation bound. The empirical risk has the minimization sign convention.

Source: Ho and Dinh, [arXiv:2105.01723v1, §3.3, proof of Theorem 1](https://arxiv.org/abs/2105.01723v1). -/
theorem meanRisk_mle_le_of_deviation (y : Sample L k) (hmle : M.IsMLE y T) {ε : ℝ}
    (hdev : |M.risk truth T y - M.meanRisk truth T L k| ≤ ε) : M.meanRisk truth T L k ≤ ε := by
  have h := (abs_le.mp hdev).1
  have h₀ := risk_mle_nonpos M truth T y hmle
  linarith

omit [Fintype S] [DecidableEq S] [∀ A : Finset S, MeasurableSpace (Tree A)] in
/-- The finite-net step of uniform concentration. If at every parameter the centered risk
can be approximated at a net point to within `ε`, a deviation of at least `t + ε` anywhere
forces a deviation of at least `t` at a net point. Summing bounds at the net points gives
a bound on the real outer probability, without a measurability assumption on the supremum.

Source: Ho and Dinh, [arXiv:2105.01723v1, proof of Lemma 3.4](https://arxiv.org/abs/2105.01723v1).

This is the finite union-bound step before substituting a covering number and Hoeffding. -/
theorem finiteNet_tail {Ω Θ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (dev : Θ → Ω → ℝ) (net : Finset Θ) {ε t B : ℝ}
    (hnet : ∀ y θ, ∃ c ∈ net, |dev θ y - dev c y| ≤ ε)
    (htail : ∀ c ∈ net, μ.real {y | t ≤ |dev c y|} ≤ B) :
    μ.real {y | ∃ θ, t + ε ≤ |dev θ y|} ≤ (net.card : ℝ) * B := by
  have hsub : {y | ∃ θ, t + ε ≤ |dev θ y|} ⊆ ⋃ c ∈ net, {y | t ≤ |dev c y|} := by
    rintro y ⟨θ, hy⟩
    obtain ⟨c, hc, hdist⟩ := hnet y θ
    refine Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hc, ?_⟩⟩
    have htri := abs_add_le (dev θ y - dev c y) (dev c y)
    rw [sub_add_cancel] at htri
    change t ≤ |dev c y|
    linarith
  calc
    _ ≤ μ.real (⋃ c ∈ net, {y | t ≤ |dev c y|}) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ c ∈ net, μ.real {y | t ≤ |dev c y|} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _c ∈ net, B := Finset.sum_le_sum htail
    _ = _ := by simp

end Domains.Biology.Phylogenetics.MLSupertree
