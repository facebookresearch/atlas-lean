/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.GenomicPrediction
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import MathlibExt.Probability.Distributions.GaussianSignalInNoise
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Group.Convolution

/-!
# Posterior mean marker effect under a point-normal prior without linkage disequilibrium

For one marker with a latent causal indicator `c`, effect `β` and estimation error `e`, where
`(c, β)` follows the point-normal prior (`c` true with probability `p`, and then
`β ~ N(0, h² / (M p))`; otherwise `β = 0`), and `e ~ N(0, 1 / N)` is independent of `(c, β)`,
the estimate `β̃ = β + e` gives the posterior causal probability
`P(c | β̃) = posteriorCausalProbability M N h² p β̃` and the posterior mean
`E[β | β̃] = (1 + M p / (N h²))⁻¹ · P(c | β̃) · β̃`, almost surely.

## Main results

* `posteriorMean_eq_pointNormal`: both identities, and their case `p = 1`.

## Implementation notes

The declarations keep the names, the namespace and the docstrings they had as wanted
statements. The proof is derived here. The law of `((c, β), e)` is the product of the prior
and `N(0, 1 / N)`, so an expectation of a function of `(c, β, e)` is `p` times an expectation
under `N(0, h² / (M p)) ⊗ N(0, 1 / N)` plus `1 - p` times one under `N(0, 1 / N)`. Under the
first, `β + e ~ N(0, h² / (M p) + 1 / N)` (`gaussianReal_conv_gaussianReal`) and
`E[β | β + e] = k (β + e)` with `k = (1 + M p / (N h²))⁻¹`, the normal–normal update
(`MetaMathlibExt.condExp_ae_eq_of_affine_add_gaussianReal`). For a Borel set `A`, this gives
`E[c; β̃ ∈ A] = p N(0, h² / (M p) + 1 / N)(A)`, which is also `E[P(c | β̃); β̃ ∈ A]` because
`P(c | b)` times the density `p φ(b; h² / (M p) + 1 / N) + (1 - p) φ(b; 1 / N)` of `β̃` is
`p φ(b; h² / (M p) + 1 / N)`; and `E[β; β̃ ∈ A] = k E[c β̃; β̃ ∈ A]`, which by the first
identity is `k E[P(c | β̃) β̃; β̃ ∈ A]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.GenomicPrediction

namespace WantedExt.Biology.PointNormalPosteriorMeanWanted

/-- Joint point-normal prior for causal status and marker effect: with probability `p`,
the marker is causal with effect `N(0, h² / (M p))`; otherwise its effect is zero. -/
noncomputable def pointNormalPrior (M : ℕ) (h2 p : ℝ) : Measure (Bool × ℝ) :=
  ENNReal.ofReal p •
      (gaussianReal 0 (Real.toNNReal (h2 / ((M : ℝ) * p)))).map (fun b => (true, b)) +
    ENNReal.ofReal (1 - p) • Measure.dirac (false, 0)

/-- For natural numbers `M` and `N` and reals `h²`, `p` and `b`, the number
`p φ(b; h²/(M p) + 1/N) / (p φ(b; h²/(M p) + 1/N) + (1 - p) φ(b; 1/N))`, where `φ(·; v)` is
the `N(0, v)` density, `h²/(M p)` is the slab variance and `1/N` the approximating sampling
variance. Vilhjálmsson et al. (2015, Appendix A, Equation A1) give it as the posterior
probability that a marker with marginal effect estimate `b` is causal. -/
noncomputable def posteriorCausalProbability (M N : ℕ) (h2 p b : ℝ) : ℝ :=
  let slabDensity := gaussianPDFReal 0
    (Real.toNNReal (h2 / ((M : ℝ) * p) + 1 / (N : ℝ))) b
  let spikeDensity := gaussianPDFReal 0 (Real.toNNReal (1 / (N : ℝ))) b
  p * slabDensity / (p * slabDensity + (1 - p) * spikeDensity)


section Proof

open scoped NNReal ENNReal

-- The posterior causal probability is measurable.
private theorem measurable_posteriorCausalProbability (M N : ℕ) (h2 p : ℝ) :
    Measurable (posteriorCausalProbability M N h2 p) := by
  unfold posteriorCausalProbability
  have h1 := measurable_gaussianPDFReal 0 (Real.toNNReal (h2 / ((M : ℝ) * p) + 1 / (N : ℝ)))
  have h2' := measurable_gaussianPDFReal 0 (Real.toNNReal (1 / (N : ℝ)))
  exact (h1.const_mul p).div ((h1.const_mul p).add (h2'.const_mul (1 - p)))

-- The posterior causal probability lies in `[0, 1]`.
private theorem posteriorCausalProbability_mem_Icc (M N : ℕ) (h2 : ℝ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (b : ℝ) : posteriorCausalProbability M N h2 p b ∈ Set.Icc (0 : ℝ) 1 := by
  unfold posteriorCausalProbability
  have hs := gaussianPDFReal_nonneg 0 (Real.toNNReal (h2 / ((M : ℝ) * p) + 1 / (N : ℝ))) b
  have hw := gaussianPDFReal_nonneg 0 (Real.toNNReal (1 / (N : ℝ))) b
  have hnum : 0 ≤ p * gaussianPDFReal 0 (Real.toNNReal (h2 / ((M : ℝ) * p) + 1 / (N : ℝ))) b :=
    mul_nonneg hp0 hs
  have hrest : 0 ≤ (1 - p) * gaussianPDFReal 0 (Real.toNNReal (1 / (N : ℝ))) b :=
    mul_nonneg (by linarith) hw
  exact ⟨div_nonneg hnum (add_nonneg hnum hrest),
    div_le_one_of_le₀ (le_add_of_nonneg_right hrest) (add_nonneg hnum hrest)⟩

-- A product of two reals of norm at most one has norm at most one.
private theorem norm_mul_le_one {x y : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]
  calc ‖x‖ * ‖y‖ ≤ 1 * 1 := mul_le_mul hx hy (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

-- An indicator of an event of `g` times `f` is the indicator of the preimage applied to `f`.
private theorem indicator_one_mul {α : Type*} (g : α → ℝ) (A : Set ℝ) (f : α → ℝ) (x : α) :
    A.indicator (fun _ => (1 : ℝ)) (g x) * f x = (g ⁻¹' A).indicator f x := by
  by_cases h : g x ∈ A <;> simp [Set.indicator, h]

-- Under `N(0, a) ⊗ N(0, v)` the sum of the coordinates is `N(0, a + v)`.
private theorem integral_add_prod_gaussianReal (a v : ℝ≥0) {G : ℝ → ℝ} (hG : Measurable G) :
    ∫ q, G (q.1 + q.2) ∂((gaussianReal 0 a).prod (gaussianReal 0 v)) =
      ∫ x, G x ∂(gaussianReal 0 (a + v)) := by
  have h : ((gaussianReal 0 a).prod (gaussianReal 0 v)).map (fun q : ℝ × ℝ => q.1 + q.2) =
      gaussianReal 0 (a + v) := by
    have := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := a) (v₂ := v)
    rw [add_zero] at this
    exact this
  rw [← h, integral_map (by fun_prop) hG.aestronglyMeasurable]

-- The normal–normal update, integrated over an event of the sum: for independent
-- `X ~ N(0, a)` and `Z ~ N(0, v)` with `v ≠ 0`,
-- `E[X; X + Z ∈ A] = a / (a + v) E[X + Z; X + Z ∈ A]`.
private theorem integral_indicator_mul_fst (a v : ℝ≥0) (hv : v ≠ 0) {A : Set ℝ}
    (hA : MeasurableSet A) :
    ∫ q, A.indicator (fun _ => (1 : ℝ)) (q.1 + q.2) * q.1
        ∂((gaussianReal 0 a).prod (gaussianReal 0 v)) =
      a / (a + v) * ∫ q, A.indicator (fun _ => (1 : ℝ)) (q.1 + q.2) * (q.1 + q.2)
        ∂((gaussianReal 0 a).prod (gaussianReal 0 v)) := by
  set P := (gaussianReal 0 a).prod (gaussianReal 0 v) with hP
  have hind : IndepFun Prod.fst Prod.snd P := by
    simpa using indepFun_prod (μ := gaussianReal 0 a) (ν := gaussianReal 0 v)
      measurable_id measurable_id
  have hXl : P.map Prod.fst = gaussianReal 0 a := by simp [hP]
  have hZl : P.map Prod.snd = gaussianReal 0 v := by simp [hP]
  have hcond := MetaMathlibExt.condExp_ae_eq_of_affine_add_gaussianReal measurable_fst
    measurable_snd hind hv hXl hZl 0 1
  have hfun : (fun ω : ℝ × ℝ => 0 + 1 * ω.1 + ω.2) = fun ω => ω.1 + ω.2 := by
    funext ω
    ring
  rw [hfun] at hcond
  have hsum : Measurable fun ω : ℝ × ℝ => ω.1 + ω.2 := measurable_fst.add measurable_snd
  have hm : MeasurableSpace.comap (fun ω : ℝ × ℝ => ω.1 + ω.2) inferInstance ≤
      (inferInstance : MeasurableSpace (ℝ × ℝ)) := hsum.comap_le
  have hS : MeasurableSet[MeasurableSpace.comap (fun ω : ℝ × ℝ => ω.1 + ω.2) inferInstance]
      ((fun ω : ℝ × ℝ => ω.1 + ω.2) ⁻¹' A) := ⟨A, hA, rfl⟩
  have hint : Integrable Prod.fst P :=
    ((memLp_id_gaussianReal (μ := 0) (v := a) 1).integrable (by norm_num)).comp_fst _
  have h1 := setIntegral_condExp hm hint hS
  have h2 : ∫ ω in (fun ω : ℝ × ℝ => ω.1 + ω.2) ⁻¹' A,
      (P[Prod.fst | MeasurableSpace.comap (fun ω : ℝ × ℝ => ω.1 + ω.2) inferInstance]) ω ∂P =
      ∫ ω in (fun ω : ℝ × ℝ => ω.1 + ω.2) ⁻¹' A, (a : ℝ) / (a + v) * (ω.1 + ω.2) ∂P := by
    refine setIntegral_congr_ae (hm _ hS) (hcond.mono fun ω h _ => ?_)
    rw [h]
    ring
  have hL : ∫ q, A.indicator (fun _ => (1 : ℝ)) (q.1 + q.2) * q.1 ∂P =
      ∫ q in (fun ω : ℝ × ℝ => ω.1 + ω.2) ⁻¹' A, q.1 ∂P := by
    rw [← integral_indicator (hm _ hS)]
    exact integral_congr_ae (ae_of_all _ fun q =>
      indicator_one_mul (fun q : ℝ × ℝ => q.1 + q.2) A (fun q => q.1) q)
  have hR : ∫ q, A.indicator (fun _ => (1 : ℝ)) (q.1 + q.2) * (q.1 + q.2) ∂P =
      ∫ q in (fun ω : ℝ × ℝ => ω.1 + ω.2) ⁻¹' A, (q.1 + q.2) ∂P := by
    rw [← integral_indicator (hm _ hS)]
    exact integral_congr_ae (ae_of_all _ fun q =>
      indicator_one_mul (fun q : ℝ × ℝ => q.1 + q.2) A (fun q => q.1 + q.2) q)
  rw [hL, hR, ← integral_const_mul, ← h1, h2]

-- An integral against the point-normal prior times a probability measure `ν` splits into `p`
-- times one against `N(0, h² / (M p)) ⊗ ν` and `1 - p` times one against `ν`.
private theorem integral_pointNormalPrior_prod (M : ℕ) (h2 : ℝ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (ν : Measure ℝ) [IsProbabilityMeasure ν] {F : (Bool × ℝ) × ℝ → ℝ}
    (hFm : Measurable F) (hF : Integrable F ((pointNormalPrior M h2 p).prod ν)) :
    ∫ z, F z ∂((pointNormalPrior M h2 p).prod ν) =
      p * ∫ q, F ((true, q.1), q.2)
          ∂((gaussianReal 0 (Real.toNNReal (h2 / ((M : ℝ) * p)))).prod ν) +
        (1 - p) * ∫ x, F ((false, 0), x) ∂ν := by
  set g := gaussianReal 0 (Real.toNNReal (h2 / ((M : ℝ) * p))) with hg
  have hslab : (g.map fun b => (true, b)).prod ν =
      (g.prod ν).map fun q : ℝ × ℝ => ((true, q.1), q.2) := by
    have h := Measure.map_prod_map g ν (f := fun b : ℝ => (true, b)) (g := id)
      (by fun_prop) measurable_id
    rw [Measure.map_id] at h
    exact h
  have hsplit : (pointNormalPrior M h2 p).prod ν =
      ENNReal.ofReal p • (g.prod ν).map (fun q : ℝ × ℝ => ((true, q.1), q.2)) +
        ENNReal.ofReal (1 - p) • ν.map (fun x => ((false, (0 : ℝ)), x)) := by
    rw [pointNormalPrior, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
      ← hg, hslab, Measure.dirac_prod]
  rw [hsplit] at hF ⊢
  rw [integral_add_measure (hF.mono_measure (Measure.le_add_right le_rfl))
      (hF.mono_measure (Measure.le_add_left le_rfl)),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (by linarith), integral_map (by fun_prop) hFm.aestronglyMeasurable,
    integral_map (by fun_prop) hFm.aestronglyMeasurable, smul_eq_mul, smul_eq_mul]

-- For a marker whose causal status and effect follow the point-normal prior and whose error,
-- independent of them, is `N(0, v)`, an expectation of a function of the three splits into `p`
-- times one under `N(0, h² / (M p)) ⊗ N(0, v)` and `1 - p` times one under `N(0, v)`.
private theorem integral_comp_triple {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : ℕ) (h2 : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v : ℝ≥0) {c : Ω → Bool} {β e : Ω → ℝ} (hm : Measurable fun ω => (c ω, β ω, e ω))
    (hPrior : HasLaw (fun ω => (c ω, β ω)) (pointNormalPrior M h2 p) μ)
    (hErr : HasLaw e (gaussianReal 0 v) μ) (hInd : IndepFun e (fun ω => (c ω, β ω)) μ)
    {F : (Bool × ℝ) × ℝ → ℝ} (hFm : Measurable F)
    (hF : Integrable (fun ω => F ((c ω, β ω), e ω)) μ) :
    ∫ ω, F ((c ω, β ω), e ω) ∂μ =
      p * ∫ q, F ((true, q.1), q.2)
          ∂((gaussianReal 0 (Real.toNNReal (h2 / ((M : ℝ) * p)))).prod (gaussianReal 0 v)) +
        (1 - p) * ∫ x, F ((false, 0), x) ∂(gaussianReal 0 v) := by
  have hcb : Measurable fun ω => (c ω, β ω) :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comp hm
  have he : Measurable e := (measurable_snd.comp measurable_snd).comp hm
  have hΦ : Measurable fun ω => ((c ω, β ω), e ω) := hcb.prodMk he
  have hlaw : μ.map (fun ω => ((c ω, β ω), e ω)) =
      (pointNormalPrior M h2 p).prod (gaussianReal 0 v) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hcb.aemeasurable he.aemeasurable).1 hInd.symm,
      hPrior.map_eq, hErr.map_eq]
  have hFint : Integrable F ((pointNormalPrior M h2 p).prod (gaussianReal 0 v)) := by
    rw [← hlaw]
    exact (integrable_map_measure hFm.aestronglyMeasurable hΦ.aemeasurable).2 hF
  rw [← integral_pointNormalPrior_prod M h2 hp0 hp1 _ hFm hFint, ← hlaw,
    integral_map hΦ.aemeasurable hFm.aestronglyMeasurable]

-- The posterior causal probability times the density
-- `p φ(b; h² / (M p) + 1 / N) + (1 - p) φ(b; 1 / N)` of the estimate is
-- `p φ(b; h² / (M p) + 1 / N)`.
private theorem mixtureDensity_mul_posteriorCausalProbability (M N : ℕ) (h2 : ℝ) {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hs : Real.toNNReal (h2 / ((M : ℝ) * p) + 1 / (N : ℝ)) ≠ 0)
    (b : ℝ) :
    (p * gaussianPDFReal 0 (Real.toNNReal (h2 / ((M : ℝ) * p) + 1 / (N : ℝ))) b +
        (1 - p) * gaussianPDFReal 0 (Real.toNNReal (1 / (N : ℝ))) b) *
        posteriorCausalProbability M N h2 p b =
      p * gaussianPDFReal 0 (Real.toNNReal (h2 / ((M : ℝ) * p) + 1 / (N : ℝ))) b := by
  have hpos : 0 < p * gaussianPDFReal 0 (Real.toNNReal (h2 / ((M : ℝ) * p) + 1 / (N : ℝ))) b :=
    mul_pos hp (gaussianPDFReal_pos _ _ _ hs)
  have hden : 0 < p * gaussianPDFReal 0 (Real.toNNReal (h2 / ((M : ℝ) * p) + 1 / (N : ℝ))) b +
      (1 - p) * gaussianPDFReal 0 (Real.toNNReal (1 / (N : ℝ))) b :=
    add_pos_of_pos_of_nonneg hpos (mul_nonneg (by linarith) (gaussianPDFReal_nonneg _ _ _))
  unfold posteriorCausalProbability
  exact mul_div_cancel₀ _ hden.ne'

-- Integrated over an event, the posterior causal probability against the law of the estimate,
-- the mixture `p N(0, h² / (M p) + 1 / N) + (1 - p) N(0, 1 / N)`, gives
-- `p N(0, h² / (M p) + 1 / N)` of the event.
private theorem integral_mixture_indicator_mul (M N : ℕ) (h2 : ℝ) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) (hs : Real.toNNReal (h2 / ((M : ℝ) * p) + 1 / (N : ℝ)) ≠ 0)
    (hw : Real.toNNReal (1 / (N : ℝ)) ≠ 0) {A : Set ℝ} (hA : MeasurableSet A) :
    p * ∫ x, A.indicator (fun _ => (1 : ℝ)) x * posteriorCausalProbability M N h2 p x
        ∂(gaussianReal 0 (Real.toNNReal (h2 / ((M : ℝ) * p) + 1 / (N : ℝ)))) +
      (1 - p) * ∫ x, A.indicator (fun _ => (1 : ℝ)) x * posteriorCausalProbability M N h2 p x
        ∂(gaussianReal 0 (Real.toNNReal (1 / (N : ℝ)))) =
      p * (gaussianReal 0 (Real.toNNReal (h2 / ((M : ℝ) * p) + 1 / (N : ℝ)))).real A := by
  set S := Real.toNNReal (h2 / ((M : ℝ) * p) + 1 / (N : ℝ))
  set W := Real.toNNReal (1 / (N : ℝ))
  set G : ℝ → ℝ := fun x => A.indicator (fun _ => (1 : ℝ)) x * posteriorCausalProbability M N h2 p x
  have hGm : Measurable G :=
    (measurable_const.indicator hA).mul (measurable_posteriorCausalProbability M N h2 p)
  have hGb : ∀ x, ‖G x‖ ≤ 1 := fun x => by
    have h := posteriorCausalProbability_mem_Icc M N h2 hp.le hp1 x
    simp only [G, Real.norm_eq_abs, abs_mul]
    have h1 : |A.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
      by_cases hx : x ∈ A <;> simp [Set.indicator, hx]
    have h2' : |posteriorCausalProbability M N h2 p x| ≤ 1 := by
      rw [abs_of_nonneg h.1]
      exact h.2
    calc |A.indicator (fun _ => (1 : ℝ)) x| * |posteriorCausalProbability M N h2 p x|
        ≤ 1 * 1 := mul_le_mul h1 h2' (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hint : ∀ V : ℝ≥0, Integrable (fun x => gaussianPDFReal 0 V x • G x) := fun V =>
    (integrable_gaussianPDFReal 0 V).mono'
      ((measurable_gaussianPDFReal 0 V).mul hGm).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
        exact mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _) (hGb x))
  rw [integral_gaussianReal_eq_integral_smul hs, integral_gaussianReal_eq_integral_smul hw,
    ← integral_const_mul, ← integral_const_mul, ← integral_add ((hint S).const_mul p)
      ((hint W).const_mul (1 - p))]
  have hpt : ∀ x, p * (gaussianPDFReal 0 S x • G x) + (1 - p) * (gaussianPDFReal 0 W x • G x) =
      gaussianPDFReal 0 S x • A.indicator (fun _ => p) x := fun x => by
    have h := mixtureDensity_mul_posteriorCausalProbability M N h2 hp hp1 hs x
    simp only [G, smul_eq_mul]
    by_cases hx : x ∈ A
    · simp only [Set.indicator, hx, ite_true, one_mul]
      linarith [h]
    · simp [Set.indicator, hx]
  simp_rw [hpt]
  rw [← integral_gaussianReal_eq_integral_smul hs, integral_indicator_const _ hA, smul_eq_mul,
    mul_comm]

end Proof

-- The proof treats each marker on its own, so it uses neither `hs2` (the model's sampling
-- variance) nor `hMarkersIndependent`; both stay part of the stated model.
set_option linter.unusedVariables false in
/-- **Posterior mean marker effect under a point-normal prior without linkage
disequilibrium.** For `M > 0` standardized, mutually unlinked markers, `N > 0` training
individuals, SNP heritability `0 < h² ≤ 1` and causal fraction `0 < p ≤ 1`, the
posterior causal probability is `posteriorCausalProbability M N h² p β̃ᵢ`, and
the posterior mean effect is `(1 + M p / (N h²))⁻¹` times that probability times `β̃ᵢ`.
At `p = 1`, the probability is one and the mean is `(1 + M / (N h²))⁻¹ β̃ᵢ`.

The standardized effect-estimate convention is the prerequisite `PRSModel`, with
`β̃ᵢ = D.betaHat i = D.beta i + D.err i` and `D.s2 = 1 / N`. The joint prior records
a latent causal indicator, independently across markers. Centered Gaussian errors
of variance `1 / N`, independent of causal status and effect, express the likelihood
`β̃ᵢ | βᵢ ~ N(βᵢ, 1 / N)`; the marker triples are independent. This uses the page's
large-`M` variance approximation, rather than `(1 - h² / M) / N`.

Random variables are assumed measurable on a probability space. Conditional causal
probability is the conditional expectation of the causal indicator. Both conditional
identities are almost-everywhere equalities, as required for conditional expectations.

Source: B. J. Vilhjálmsson, J. Yang, H. K. Finucane, et al., “Modeling Linkage
Disequilibrium Increases Accuracy of Polygenic Risk Scores”, American Journal of
Human Genetics 97 (2015), 576–592, Appendix A.
https://doi.org/10.1016/j.ajhg.2015.09.001 -/
theorem posteriorMean_eq_pointNormal
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M N : ℕ) (D : PRSModel μ M) (p : ℝ) (causal : Fin M → Ω → Bool)
    (hM : 0 < M) (hN : 0 < N) (hh2 : 0 < D.h2 ∧ D.h2 ≤ 1)
    (hp : 0 < p ∧ p ≤ 1) (hs2 : D.s2 = 1 / (N : ℝ))
    (hMeasurable : ∀ i, Measurable (fun ω => (causal i ω, D.beta i ω, D.err i ω)))
    (hPrior : ∀ i, HasLaw (fun ω => (causal i ω, D.beta i ω))
      (pointNormalPrior M D.h2 p) μ)
    (hError : ∀ i, HasLaw (D.err i) (gaussianReal 0 (Real.toNNReal (1 / (N : ℝ)))) μ)
    (hErrorIndependent : ∀ i, IndepFun (D.err i) (fun ω => (causal i ω, D.beta i ω)) μ)
    (hMarkersIndependent : iIndepFun
      (fun i ω => (causal i ω, D.beta i ω, D.err i ω)) μ) :
    ∀ i : Fin M,
      (μ[fun ω => if causal i ω then (1 : ℝ) else 0 |
          MeasurableSpace.comap (D.betaHat i) inferInstance] =ᵐ[μ]
        fun ω => posteriorCausalProbability M N D.h2 p (D.betaHat i ω)) ∧
      (μ[D.beta i | MeasurableSpace.comap (D.betaHat i) inferInstance] =ᵐ[μ]
        fun ω => (1 + (M : ℝ) * p / ((N : ℝ) * D.h2))⁻¹ *
          posteriorCausalProbability M N D.h2 p (D.betaHat i ω) * D.betaHat i ω) ∧
      (p = 1 →
        (∀ b : ℝ, posteriorCausalProbability M N D.h2 p b = 1) ∧
        (μ[D.beta i | MeasurableSpace.comap (D.betaHat i) inferInstance] =ᵐ[μ]
          fun ω => (1 + (M : ℝ) / ((N : ℝ) * D.h2))⁻¹ * D.betaHat i ω)) := by
  intro i
  -- The marker's causal status, effect, error and estimate.
  have hmeas := hMeasurable i
  have hc : Measurable (causal i) := measurable_fst.comp hmeas
  have hβ : Measurable (D.beta i) := (measurable_fst.comp measurable_snd).comp hmeas
  have he : Measurable (D.err i) := (measurable_snd.comp measurable_snd).comp hmeas
  have hbt : Measurable (D.betaHat i) := hβ.add he
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsl : (0 : ℝ) < D.h2 / ((M : ℝ) * p) := div_pos hh2.1 (mul_pos hMpos hp.1)
  have hno : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.2 hNpos
  set a : NNReal := Real.toNNReal (D.h2 / ((M : ℝ) * p)) with ha
  set w : NNReal := Real.toNNReal (1 / (N : ℝ)) with hw
  have hw0 : w ≠ 0 := (Real.toNNReal_pos.2 hno).ne'
  have haw : a + w = Real.toNNReal (D.h2 / ((M : ℝ) * p) + 1 / (N : ℝ)) :=
    (Real.toNNReal_add hsl.le hno.le).symm
  have hs0 : Real.toNNReal (D.h2 / ((M : ℝ) * p) + 1 / (N : ℝ)) ≠ 0 :=
    (Real.toNNReal_pos.2 (add_pos hsl hno)).ne'
  have hk : (a : ℝ) / (a + w) = (1 + (M : ℝ) * p / ((N : ℝ) * D.h2))⁻¹ := by
    rw [ha, hw, Real.coe_toNNReal _ hsl.le, Real.coe_toNNReal _ hno.le]
    have h1 : D.h2 ≠ 0 := hh2.1.ne'
    have h2 : p ≠ 0 := hp.1.ne'
    have h3 : (M : ℝ) ≠ 0 := hMpos.ne'
    have h4 : (N : ℝ) ≠ 0 := hNpos.ne'
    field_simp
  set ind : Ω → ℝ := fun ω => if causal i ω then (1 : ℝ) else 0 with hind
  have hindm : Measurable ind := (measurable_of_countable fun b : Bool =>
    if b then (1 : ℝ) else 0).comp hc
  have hind_le : ∀ ω, ‖ind ω‖ ≤ 1 := fun ω => by
    by_cases h : causal i ω <;> simp [ind, h]
  have hint_ind : Integrable ind μ :=
    Integrable.of_bound hindm.aestronglyMeasurable 1 (ae_of_all _ hind_le)
  have hint_β : Integrable (D.beta i) μ := (D.memLp_beta i).integrable one_le_two
  have hint_e : Integrable (D.err i) μ := (D.memLp_err i).integrable one_le_two
  have hint_bt : Integrable (D.betaHat i) μ := hint_β.add hint_e
  have hpcp_m := measurable_posteriorCausalProbability M N D.h2 p
  have hpcp_le : ∀ b, ‖posteriorCausalProbability M N D.h2 p b‖ ≤ 1 := fun b => by
    have h := posteriorCausalProbability_mem_Icc M N D.h2 hp.1.le hp.2 b
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  have hind_A : ∀ A : Set ℝ, ∀ x, ‖A.indicator (fun _ => (1 : ℝ)) x‖ ≤ 1 := fun A x => by
    by_cases hx : x ∈ A <;> simp [Set.indicator, hx]
  have hindA_m : ∀ A : Set ℝ, MeasurableSet A →
      Measurable fun z : (Bool × ℝ) × ℝ => A.indicator (fun _ => (1 : ℝ)) (z.1.2 + z.2) :=
    fun A hA => (measurable_const.indicator hA).comp
      ((measurable_snd.comp measurable_fst).add measurable_snd)
  have hcz : Measurable fun z : (Bool × ℝ) × ℝ => if z.1.1 then (1 : ℝ) else 0 :=
    (measurable_of_countable fun b : Bool => if b then (1 : ℝ) else 0).comp
      (measurable_fst.comp measurable_fst)
  -- Integrals over an event of the estimate.
  have hm : MeasurableSpace.comap (D.betaHat i) inferInstance ≤
      (inferInstance : MeasurableSpace Ω) := hbt.comap_le
  have hset : ∀ A : Set ℝ, MeasurableSet A → ∀ X : Ω → ℝ,
      ∫ ω in D.betaHat i ⁻¹' A, X ω ∂μ =
        ∫ ω, A.indicator (fun _ => (1 : ℝ)) (D.beta i ω + D.err i ω) * X ω ∂μ := by
    intro A hA X
    rw [← integral_indicator (hbt hA)]
    exact integral_congr_ae (ae_of_all _ fun ω => (indicator_one_mul (D.betaHat i) A X ω).symm)
  have hsplit := fun {F : (Bool × ℝ) × ℝ → ℝ} (hFm : Measurable F)
      (hF : Integrable (fun ω => F ((causal i ω, D.beta i ω), D.err i ω)) μ) =>
    integral_comp_triple M D.h2 hp.1.le hp.2 w hmeas (hPrior i) (hError i)
      (hErrorIndependent i) hFm hF
  -- `E[c; β̃ ∈ A] = p N(0, h² / (M p) + 1 / N)(A)`.
  have hI : ∀ A : Set ℝ, MeasurableSet A →
      ∫ ω, A.indicator (fun _ => (1 : ℝ)) (D.beta i ω + D.err i ω) * ind ω ∂μ =
        p * (gaussianReal 0 (a + w)).real A := by
    intro A hA
    refine (hsplit (F := fun z => A.indicator (fun _ => (1 : ℝ)) (z.1.2 + z.2) *
      (if z.1.1 then (1 : ℝ) else 0)) ((hindA_m A hA).mul hcz)
      (Integrable.of_bound (((measurable_const.indicator hA).comp hbt).mul
        hindm).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
          exact norm_mul_le_one (hind_A A _) (hind_le ω)))).trans ?_
    simp only [ite_true, mul_one, Bool.false_eq_true, ite_false, mul_zero, integral_zero,
      add_zero]
    rw [integral_add_prod_gaussianReal a w (G := A.indicator fun _ => (1 : ℝ))
      (measurable_const.indicator hA), integral_indicator_const _ hA, smul_eq_mul, mul_one]
  -- `E[P(c | β̃); β̃ ∈ A] = p N(0, h² / (M p) + 1 / N)(A)`.
  have hII : ∀ A : Set ℝ, MeasurableSet A →
      ∫ ω, A.indicator (fun _ => (1 : ℝ)) (D.beta i ω + D.err i ω) *
          posteriorCausalProbability M N D.h2 p (D.betaHat i ω) ∂μ =
        p * (gaussianReal 0 (a + w)).real A := by
    intro A hA
    refine (hsplit (F := fun z => A.indicator (fun _ => (1 : ℝ)) (z.1.2 + z.2) *
      posteriorCausalProbability M N D.h2 p (z.1.2 + z.2))
      ((hindA_m A hA).mul (hpcp_m.comp ((measurable_snd.comp measurable_fst).add
        measurable_snd)))
      (Integrable.of_bound (((measurable_const.indicator hA).comp hbt).mul
        (hpcp_m.comp hbt)).aestronglyMeasurable 1 (ae_of_all _ fun ω =>
          norm_mul_le_one (hind_A A _) (hpcp_le _)))).trans ?_
    simp only [zero_add]
    rw [integral_add_prod_gaussianReal a w
      (G := fun x => A.indicator (fun _ => (1 : ℝ)) x * posteriorCausalProbability M N D.h2 p x)
      ((measurable_const.indicator hA).mul hpcp_m), haw]
    exact integral_mixture_indicator_mul M N D.h2 hp.1 hp.2 hs0 hw0 hA
  -- `E[β; β̃ ∈ A] = p (a / (a + w)) E'[X + Z; X + Z ∈ A]` under `N(0, a) ⊗ N(0, w)`.
  have hIII : ∀ A : Set ℝ, MeasurableSet A →
      ∫ ω, A.indicator (fun _ => (1 : ℝ)) (D.beta i ω + D.err i ω) * D.beta i ω ∂μ =
        p * ((a : ℝ) / (a + w) * ∫ q, A.indicator (fun _ => (1 : ℝ)) (q.1 + q.2) * (q.1 + q.2)
          ∂((gaussianReal 0 a).prod (gaussianReal 0 w))) := by
    intro A hA
    refine (hsplit (F := fun z => A.indicator (fun _ => (1 : ℝ)) (z.1.2 + z.2) * z.1.2)
      ((hindA_m A hA).mul (measurable_snd.comp measurable_fst))
      (hint_β.bdd_mul ((measurable_const.indicator hA).comp hbt).aestronglyMeasurable
        (ae_of_all _ fun ω => hind_A A _))).trans ?_
    simp only [mul_zero, integral_zero, add_zero]
    rw [integral_indicator_mul_fst a w hw0 hA]
  -- `E[c β̃; β̃ ∈ A] = p E'[X + Z; X + Z ∈ A]` under `N(0, a) ⊗ N(0, w)`.
  have hIII' : ∀ A : Set ℝ, MeasurableSet A →
      ∫ ω, A.indicator (fun _ => (1 : ℝ)) (D.beta i ω + D.err i ω) * (ind ω * D.betaHat i ω) ∂μ =
        p * ∫ q, A.indicator (fun _ => (1 : ℝ)) (q.1 + q.2) * (q.1 + q.2)
          ∂((gaussianReal 0 a).prod (gaussianReal 0 w)) := by
    intro A hA
    have hbd : Integrable (fun ω => (A.indicator (fun _ => (1 : ℝ)) (D.beta i ω + D.err i ω) *
        ind ω) * D.betaHat i ω) μ :=
      hint_bt.bdd_mul (((measurable_const.indicator hA).comp hbt).mul
        hindm).aestronglyMeasurable (ae_of_all _ fun ω => norm_mul_le_one (hind_A A _)
          (hind_le ω))
    refine (hsplit (F := fun z => A.indicator (fun _ => (1 : ℝ)) (z.1.2 + z.2) *
      ((if z.1.1 then (1 : ℝ) else 0) * (z.1.2 + z.2)))
      ((hindA_m A hA).mul (hcz.mul ((measurable_snd.comp measurable_fst).add measurable_snd)))
      (hbd.congr (ae_of_all _ fun ω => mul_assoc _ _ _))).trans ?_
    simp only [ite_true, one_mul, Bool.false_eq_true, ite_false, zero_mul, mul_zero,
      integral_zero, add_zero]
    rfl
  -- The posterior causal probability.
  have hpcp_int : Integrable (fun ω => posteriorCausalProbability M N D.h2 p (D.betaHat i ω)) μ :=
    Integrable.of_bound (hpcp_m.comp hbt).aestronglyMeasurable 1 (ae_of_all _ fun ω => hpcp_le _)
  have hpart1 : μ[ind | MeasurableSpace.comap (D.betaHat i) inferInstance] =ᵐ[μ]
      fun ω => posteriorCausalProbability M N D.h2 p (D.betaHat i ω) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm hint_ind
      (fun s _ _ => hpcp_int.integrableOn) (fun s hs _ => ?_)
      (hpcp_m.comp (comap_measurable (D.betaHat i))).aestronglyMeasurable).symm
    obtain ⟨A, hA, rfl⟩ := hs
    rw [hset A hA, hset A hA, hII A hA, hI A hA]
  -- The posterior mean.
  have hpull : ∀ A : Set ℝ, MeasurableSet A →
      ∫ ω in D.betaHat i ⁻¹' A,
          posteriorCausalProbability M N D.h2 p (D.betaHat i ω) * D.betaHat i ω ∂μ =
        ∫ ω in D.betaHat i ⁻¹' A, ind ω * D.betaHat i ω ∂μ := by
    intro A hA
    have hprod : Integrable (D.betaHat i * ind) μ :=
      hint_bt.mul_bdd hindm.aestronglyMeasurable (ae_of_all _ hind_le)
    have hbt_m : StronglyMeasurable[MeasurableSpace.comap (D.betaHat i) inferInstance]
        (D.betaHat i) := (comap_measurable (D.betaHat i)).stronglyMeasurable
    have h1 := condExp_mul_of_stronglyMeasurable_left hbt_m hprod hint_ind
    calc ∫ ω in D.betaHat i ⁻¹' A,
          posteriorCausalProbability M N D.h2 p (D.betaHat i ω) * D.betaHat i ω ∂μ
        = ∫ ω in D.betaHat i ⁻¹' A, (D.betaHat i *
            μ[ind | MeasurableSpace.comap (D.betaHat i) inferInstance]) ω ∂μ :=
          setIntegral_congr_ae (hbt hA) (hpart1.mono fun ω h _ => by
            simp only [Pi.mul_apply, h, mul_comm])
      _ = ∫ ω in D.betaHat i ⁻¹' A,
            (μ[D.betaHat i * ind | MeasurableSpace.comap (D.betaHat i) inferInstance]) ω ∂μ :=
          setIntegral_congr_ae (hbt hA) (h1.mono fun ω h _ => h.symm)
      _ = ∫ ω in D.betaHat i ⁻¹' A, (D.betaHat i * ind) ω ∂μ :=
          setIntegral_condExp hm hprod ⟨A, hA, rfl⟩
      _ = ∫ ω in D.betaHat i ⁻¹' A, ind ω * D.betaHat i ω ∂μ := by
          simp only [Pi.mul_apply, mul_comm]
  have hg_int : Integrable (fun ω => (1 + (M : ℝ) * p / ((N : ℝ) * D.h2))⁻¹ *
      posteriorCausalProbability M N D.h2 p (D.betaHat i ω) * D.betaHat i ω) μ :=
    hint_bt.bdd_mul ((hpcp_m.comp hbt).const_mul _).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hpcp_le _) (norm_nonneg _))
  have hpart2 : μ[D.beta i | MeasurableSpace.comap (D.betaHat i) inferInstance] =ᵐ[μ]
      fun ω => (1 + (M : ℝ) * p / ((N : ℝ) * D.h2))⁻¹ *
        posteriorCausalProbability M N D.h2 p (D.betaHat i ω) * D.betaHat i ω := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm hint_β
      (fun s _ _ => hg_int.integrableOn) (fun s hs _ => ?_)
      ((((hpcp_m.comp (comap_measurable (D.betaHat i))).const_mul _).mul
        (comap_measurable (D.betaHat i))).aestronglyMeasurable)).symm
    obtain ⟨A, hA, rfl⟩ := hs
    simp_rw [mul_assoc]
    rw [integral_const_mul, hpull A hA, hset A hA, hset A hA, hIII A hA, hIII' A hA, ← hk]
    ring
  refine ⟨hpart1, hpart2, fun hp1 => ?_⟩
  have hpcp1 : ∀ b : ℝ, posteriorCausalProbability M N D.h2 p b = 1 := fun b => by
    have hs : 0 < gaussianPDFReal 0 (Real.toNNReal (D.h2 / ((M : ℝ) * p) + 1 / (N : ℝ))) b :=
      gaussianPDFReal_pos _ _ _ hs0
    unfold posteriorCausalProbability
    rw [hp1] at hs ⊢
    simp only [one_mul, sub_self, zero_mul, add_zero]
    exact div_self hs.ne'
  refine ⟨hpcp1, hpart2.trans (ae_of_all _ fun ω => ?_)⟩
  simp only []
  rw [hpcp1 (D.betaHat i ω), mul_one, hp1, mul_one]

end WantedExt.Biology.PointNormalPosteriorMeanWanted
