/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi

/-!
# Adaptive estimation of a centre of symmetry

`exists_adaptive_location_estimator`: in the semiparametric model of a centre of symmetry with
unknown symmetric shape `G` of finite Fisher information `I(G)`, there are measurable,
translation and scale equivariant estimators attaining the information bound `I(G)⁻¹` of the
model in which `G` is known. P. J. Bickel records the result and attributes it to R. Beran
(1974) and C. J. Stone (1975). The estimator below and its proof are derived here; the score is
chosen from a countable family by an empirical criterion, as described next.

## Construction

The sample is split into three blocks: a pair `(x₀, x₁)` giving the scale `s = |x₀ - x₁|`, a
selection block of size `a = (K + 1)⁶`, where `K` is the largest integer with `(K + 1)¹² ≤ n`
(so `a ≤ √n`), and a correction block with the remaining `b = n - 2 - a` observations; both
other blocks are divided by `s`. On the selection block a score is chosen among the first
`K + 1` functions of a countable family of odd smooth functions with compact support (odd parts
of rational polynomials times smooth cutoffs, dense in the odd part of `L²(G)` for every
symmetric `G`), by minimizing the empirical criterion `a⁻¹ ∑ (φ(r)² - 2 φ'(r))` over the
residuals `r` of the block about its arctan M-estimator. By integration by parts, for `X ∼ G`
with density `g` and location score `ψ = -g'/g`, the mean of `φ(X)² - 2 φ'(X)` is
`‖φ - ψ‖² - ‖ψ‖²` in `L²(G)`: up to the constant `‖ψ‖²`, twice the score-matching objective of
[A. Hyvärinen, *Estimation of non-normalized statistical models by score matching*
(§2, Theorem 1)][hyvarinen2005scorematching] in one dimension, with the model score written
`-φ`. On the correction block one Newton step from its arctan M-estimator with the selected
score gives the estimate, which is multiplied back by `s`. Samples with `x₀ = x₁` are estimated
by `x₀`, and samples too small for the three blocks by their mean.

## Proof

All estimates are Chebyshev bounds. The arctan M-estimator is `√m`-consistent for every
symmetric law. The criterion converges uniformly over `k ≤ K` because `K` grows slowly, so the
selected score converges to `ψ` in `L²(G)`. Conditionally on the selection block, the one-step
estimator is asymptotically linear with influence function `ψ / I(G)`, uniformly over scores
close to `ψ` with slowly growing bounds. Fubini's theorem over the blocks, dominated
convergence over the scale pair, and the central limit theorem give the Gaussian limit.

## References

* [P. J. Bickel, *On adaptive estimation*][bickel1982adaptive]
* [A. Hyvärinen, *Estimation of non-normalized statistical models by score matching*
  (§2, Theorem 1)][hyvarinen2005scorematching]
* [C. J. Stone, *Adaptive maximum likelihood estimators of a location parameter*][stone1975adaptive]
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MathlibExt.Probability.Statistics.EfficiencyWanted

/-- Chebyshev's inequality for a sum of i.i.d. terms `h (w j)` under the product measure. -/
private lemma cheb_sum {G : Measure ℝ} [IsProbabilityMeasure G] {h : ℝ → ℝ} (hh : MemLp h 2 G)
    (m : ℕ) {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin m => G) {w | c ≤ |∑ j, h (w j) - m * ∫ x, h x ∂G|} ≤
      ENNReal.ofReal (m * (∫ x, h x ^ 2 ∂G) / c ^ 2) := by
  have hmem : ∀ j : Fin m,
      MemLp (fun w : Fin m → ℝ => h (w j)) 2 (Measure.pi fun _ : Fin m => G) := fun j =>
    hh.comp_measurePreserving (measurePreserving_eval (fun _ => G) j)
  have hX : MemLp (fun w : Fin m → ℝ => ∑ j, h (w j)) 2 (Measure.pi fun _ : Fin m => G) :=
    memLp_finsetSum _ fun j _ => hmem j
  have hmean : ∫ w, ∑ j, h (w j) ∂(Measure.pi fun _ : Fin m => G) = m * ∫ x, h x ∂G := by
    rw [integral_finsetSum _ fun j _ => (hmem j).integrable one_le_two]
    simp [integral_comp_eval (μ := fun _ : Fin m => G) hh.aestronglyMeasurable]
  have hvar : Var[fun w : Fin m → ℝ => ∑ j, h (w j); Measure.pi fun _ : Fin m => G] =
      m * Var[h; G] := by
    have := variance_sum_pi (μ := fun _ : Fin m => G) (X := fun _ => h) (fun _ => hh)
    have e : (∑ i : Fin m, fun ω : Fin m → ℝ => h (ω i)) = fun w => ∑ j, h (w j) := by
      ext w; simp
    rw [e] at this
    rw [this]
    simp
  have hvle : Var[h; G] ≤ ∫ x, h x ^ 2 ∂G := by
    simpa using variance_le_expectation_sq hh.aestronglyMeasurable
  have key := meas_ge_le_variance_div_sq hX hc
  rw [hmean, hvar] at key
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr

/-- Splitting a sample of size `a + b` into its first `a` and last `b` coordinates. -/
private lemma measurePreserving_split (G : Measure ℝ) [IsProbabilityMeasure G] {a b n : ℕ}
    (h : a + b = n) :
    MeasurePreserving (fun x : Fin n → ℝ => ((fun i : Fin a => x ⟨i, by have := i.isLt; omega⟩),
      (fun j : Fin b => x ⟨a + j, by have := j.isLt; omega⟩)))
      (Measure.pi fun _ => G) ((Measure.pi fun _ => G).prod (Measure.pi fun _ => G)) := by
  subst h
  have h1 := (measurePreserving_piCongrLeft (fun _ : Fin (a + b) => G) finSumFinEquiv).symm
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => G)
  convert h2.comp h1 using 1
  funext x
  simp [MeasurableEquiv.coe_sumPiEquivProdPi, MeasurableEquiv.piCongrLeft, Equiv.sumPiEquivProdPi]
  constructor <;> rfl

private lemma sum_split {a b n : ℕ} (h : a + b = n) (f : Fin n → ℝ) :
    ∑ i, f i = ∑ i : Fin a, f ⟨i, by have := i.isLt; omega⟩ +
      ∑ j : Fin b, f ⟨a + j, by have := j.isLt; omega⟩ := by
  subst h
  exact Fin.sum_univ_add f

private lemma pi_map_div (G : Measure ℝ) [IsProbabilityMeasure G] (m : ℕ) (s : ℝ) :
    (Measure.pi fun _ : Fin m => G).map (fun w j => w j / s) =
      Measure.pi fun _ : Fin m => G.map (fun x => x / s) := by
  exact Measure.pi_map_pi (fun _ => (measurable_id.div_const s).aemeasurable)

/-- For a law symmetric about `0`, `∫ f (-x) dG = ∫ f dG`. -/
private lemma integral_comp_neg_of_symm {G : Measure ℝ} (hG : G.map (fun x => -x) = G)
    (f : ℝ → ℝ) : ∫ x, f (-x) ∂G = ∫ x, f x ∂G :=
  haveI : G.IsNegInvariant := ⟨hG⟩
  integral_neg_eq_self f G

private lemma integral_eq_zero_of_odd {G : Measure ℝ} (hG : G.map (fun x => -x) = G) {f : ℝ → ℝ}
    (hodd : ∀ x, f (-x) = -f x) : ∫ x, f x ∂G = 0 := by
  have h := integral_comp_neg_of_symm hG f
  simp_rw [hodd, integral_neg] at h
  linarith

/-- The arctan estimating function of a sample at the location `t`. -/
private noncomputable def atScore {m : ℕ} (w : Fin m → ℝ) (t : ℝ) : ℝ := ∑ j, Real.arctan (w j - t)

/-- The arctan M-estimator of location: the root of `atScore w`. -/
private noncomputable def mEst {m : ℕ} (w : Fin m → ℝ) : ℝ := sInf {t | atScore w t ≤ 0}

private lemma atScore_anti {m : ℕ} (w : Fin m → ℝ) : Antitone (atScore w) := by
  intro s t hst
  unfold atScore
  gcongr with j

private lemma atScore_add {m : ℕ} (w : Fin m → ℝ) (c t : ℝ) :
    atScore (fun j => w j + c) t = atScore w (t - c) := by
  unfold atScore
  congr 1
  ext j
  ring_nf

private lemma atScore_pos_of_gt {m : ℕ} (hm : 0 < m) (w : Fin m → ℝ) {t : ℝ} (h : ∀ j, t < w j) :
    0 < atScore w t := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold atScore
  refine Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty
  have := Real.arctan_strictMono (sub_pos.mpr (h j))
  rwa [Real.arctan_zero] at this

private lemma atScore_neg_of_lt {m : ℕ} (hm : 0 < m) (w : Fin m → ℝ) {t : ℝ} (h : ∀ j, w j < t) :
    atScore w t < 0 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold atScore
  refine Finset.sum_neg (fun j _ => ?_) Finset.univ_nonempty
  have := Real.arctan_strictMono (sub_neg.mpr (h j))
  rwa [Real.arctan_zero] at this

private lemma abs_le_sum_abs {m : ℕ} (w : Fin m → ℝ) (j : Fin m) : |w j| ≤ ∑ i, |w i| :=
  Finset.single_le_sum (f := fun i => |w i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

private lemma mEst_set_nonempty {m : ℕ} (hm : 0 < m) (w : Fin m → ℝ) :
    {t | atScore w t ≤ 0}.Nonempty :=
  ⟨∑ i, |w i| + 1, (atScore_neg_of_lt hm w fun j => by
    have := abs_le_sum_abs w j; have := le_abs_self (w j); linarith).le⟩

private lemma mEst_set_bdd {m : ℕ} (hm : 0 < m) (w : Fin m → ℝ) :
    BddBelow {t | atScore w t ≤ 0} := by
  refine ⟨-(∑ i, |w i|) - 1, fun t ht => ?_⟩
  by_contra hlt
  push Not at hlt
  have := atScore_pos_of_gt hm w (t := t) fun j => by
    have := abs_le_sum_abs w j; have := neg_abs_le (w j); linarith
  exact absurd ht (not_le.mpr this)

private lemma mEst_lt_iff {m : ℕ} (hm : 0 < m) (w : Fin m → ℝ) (c : ℝ) :
    mEst w < c ↔ ∃ t, atScore w t ≤ 0 ∧ t < c := by
  unfold mEst
  rw [csInf_lt_iff (mEst_set_bdd hm w) (mEst_set_nonempty hm w)]
  simp

private lemma atScore_pos_of_lt_mEst {m : ℕ} (hm : 0 < m) (w : Fin m → ℝ) {t : ℝ} (h : t < mEst w) :
    0 < atScore w t := by
  by_contra hle
  push Not at hle
  exact absurd (csInf_le (mEst_set_bdd hm w) hle) (not_le.mpr h)

private lemma atScore_nonpos_of_mEst_lt {m : ℕ} (hm : 0 < m) (w : Fin m → ℝ) {t : ℝ}
    (h : mEst w < t) :
    atScore w t ≤ 0 := by
  obtain ⟨s, hs, hst⟩ := (mEst_lt_iff hm w t).1 h
  exact (atScore_anti w hst.le).trans hs

private lemma mEst_add {m : ℕ} (hm : 0 < m) (w : Fin m → ℝ) (c : ℝ) :
    mEst (fun j => w j + c) = mEst w + c := by
  have key : ∀ d, mEst (fun j => w j + c) < d ↔ mEst w + c < d := by
    intro d
    rw [mEst_lt_iff hm, ← lt_sub_iff_add_lt, mEst_lt_iff hm]
    constructor
    · rintro ⟨t, ht, htd⟩
      exact ⟨t - c, by rwa [atScore_add] at ht, by linarith⟩
    · rintro ⟨t, ht, htd⟩
      exact ⟨t + c, by rw [atScore_add]; simpa using ht, by linarith⟩
  apply le_antisymm
  · by_contra h
    push Not at h
    exact lt_irrefl _ ((key _).2 h)
  · by_contra h
    push Not at h
    exact lt_irrefl _ ((key _).1 h)

private lemma measurable_atScore_left {m : ℕ} (t : ℝ) :
    Measurable fun w : Fin m → ℝ => atScore w t := by
  unfold atScore
  fun_prop

private lemma measurable_mEst (m : ℕ) : Measurable (mEst : (Fin m → ℝ) → ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Subsingleton.measurable
  · refine measurable_of_Iio fun c => ?_
    have : (mEst : (Fin m → ℝ) → ℝ) ⁻¹' Set.Iio c =
        ⋃ q : ℚ, ({_w : Fin m → ℝ | (q : ℝ) < c} ∩ {w | atScore w q ≤ 0}) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      rw [mEst_lt_iff hm]
      constructor
      · rintro ⟨t, ht, htc⟩
        obtain ⟨q, htq, hqc⟩ := exists_rat_btwn htc
        exact ⟨q, hqc, (atScore_anti w htq.le).trans ht⟩
      · rintro ⟨q, hqc, hq⟩
        exact ⟨q, hq, hqc⟩
    rw [this]
    exact MeasurableSet.iUnion fun q =>
      (MeasurableSet.const _).inter (measurableSet_le (measurable_atScore_left _) measurable_const)

private lemma arctan_sub_le (x : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.arctan (x - t) ≤ Real.arctan x - t / (3 + 2 * x ^ 2) := by
  rcases ht0.eq_or_lt with rfl | htpos
  · simp
  obtain ⟨ξ, hξ, hder⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun y => 1 / (1 + y ^ 2))
    (show x - t < x by linarith) Real.continuous_arctan.continuousOn
    (fun y _ => Real.hasDerivAt_arctan y)
  have hxt : x - (x - t) = t := by ring
  rw [hxt] at hder
  have hξ2 : ξ ^ 2 ≤ 2 + 2 * x ^ 2 := by
    obtain ⟨h1, h2⟩ := hξ
    nlinarith [sq_nonneg (x + (x - ξ))]
  have key : t / (3 + 2 * x ^ 2) ≤ t * (1 / (1 + ξ ^ 2)) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (by linarith)) ht0
  rw [hder] at key
  have : t * ((Real.arctan x - Real.arctan (x - t)) / t) =
      Real.arctan x - Real.arctan (x - t) := by
    field_simp
  linarith

private lemma integrable_arctan_comp {G : Measure ℝ} [IsProbabilityMeasure G] (t : ℝ) :
    Integrable (fun x => Real.arctan (x - t)) G :=
  Integrable.of_bound (by fun_prop) (Real.pi / 2) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)

private lemma memLp_arctan_comp {G : Measure ℝ} [IsProbabilityMeasure G] (t : ℝ) :
    MemLp (fun x => Real.arctan (x - t)) 2 G :=
  MemLp.of_bound (by fun_prop) (Real.pi / 2) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)

private lemma integrable_inv_quad {G : Measure ℝ} [IsProbabilityMeasure G] :
    Integrable (fun x : ℝ => 1 / (3 + 2 * x ^ 2)) G :=
  Integrable.of_bound ((continuous_const.div
    (show Continuous fun x : ℝ => 3 + 2 * x ^ 2 by fun_prop)
    fun x => by positivity).aestronglyMeasurable)
    (1 / 3) (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    gcongr
    nlinarith [sq_nonneg x])

private lemma integral_inv_quad_pos {G : Measure ℝ} [IsProbabilityMeasure G] :
    0 < ∫ x, 1 / (3 + 2 * x ^ 2) ∂G := by
  rw [integral_pos_iff_support_of_nonneg (fun x => by positivity) integrable_inv_quad]
  have : Function.support (fun x : ℝ => 1 / (3 + 2 * x ^ 2)) = Set.univ := by
    ext x
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    positivity
  rw [this, measure_univ]
  exact one_pos

private lemma integral_arctan_sub_le {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG : G.map (fun x => -x) = G) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ x, Real.arctan (x - t) ∂G ≤ -(t * ∫ x, 1 / (3 + 2 * x ^ 2) ∂G) := by
  have hA : Integrable (fun x => Real.arctan x) G := by
    simpa using integrable_arctan_comp (G := G) 0
  have hint2 : Integrable (fun x => Real.arctan x - t * (1 / (3 + 2 * x ^ 2))) G :=
    hA.sub (integrable_inv_quad.const_mul t)
  calc ∫ x, Real.arctan (x - t) ∂G
      ≤ ∫ x, (Real.arctan x - t * (1 / (3 + 2 * x ^ 2))) ∂G :=
        integral_mono (integrable_arctan_comp t) hint2 fun x => by
          have := arctan_sub_le x ht0 ht1
          rw [mul_one_div]
          exact this
    _ = ∫ x, Real.arctan x ∂G - t * ∫ x, 1 / (3 + 2 * x ^ 2) ∂G := by
        rw [integral_sub hA (integrable_inv_quad.const_mul t), integral_const_mul]
    _ = -(t * ∫ x, 1 / (3 + 2 * x ^ 2) ∂G) := by
        rw [integral_eq_zero_of_odd hG Real.arctan_neg]
        ring

private lemma integral_arctan_add_ge {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG : G.map (fun x => -x) = G) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * ∫ x, 1 / (3 + 2 * x ^ 2) ∂G ≤ ∫ x, Real.arctan (x - -t) ∂G := by
  have h1 : ∫ x, Real.arctan (-x - -t) ∂G = ∫ x, Real.arctan (x - -t) ∂G :=
    integral_comp_neg_of_symm hG fun x => Real.arctan (x - -t)
  have h2 : ∫ x, Real.arctan (-x - -t) ∂G = -∫ x, Real.arctan (x - t) ∂G := by
    rw [← integral_neg]
    congr 1
    ext x
    rw [← Real.arctan_neg]
    ring_nf
  rw [← h1, h2]
  linarith [integral_arctan_sub_le hG ht0 ht1]

private lemma integral_arctan_sq_le {G : Measure ℝ} [IsProbabilityMeasure G] (t : ℝ) :
    ∫ x, Real.arctan (x - t) ^ 2 ∂G ≤ Real.pi ^ 2 / 4 := by
  have hb : ∀ x : ℝ, Real.arctan (x - t) ^ 2 ≤ Real.pi ^ 2 / 4 := fun x => by
    have h1 := Real.neg_pi_div_two_lt_arctan (x - t)
    have h2 := Real.arctan_lt_pi_div_two (x - t)
    nlinarith
  calc ∫ x, Real.arctan (x - t) ^ 2 ∂G ≤ ∫ _x, Real.pi ^ 2 / 4 ∂G :=
        integral_mono (memLp_arctan_comp t).integrable_sq (integrable_const _) hb
    _ = Real.pi ^ 2 / 4 := by simp

/-- The tail of the arctan M-estimator, by Chebyshev's inequality at the two levels `± t`. -/
private lemma mEst_tail {G : Measure ℝ} [IsProbabilityMeasure G] (hG : G.map (fun x => -x) = G)
    {m : ℕ} (hm : 0 < m) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (Measure.pi fun _ : Fin m => G) {w | t < |mEst w|} ≤
      2 * ENNReal.ofReal (m * (Real.pi ^ 2 / 4) /
        (m * t * ∫ x, 1 / (3 + 2 * x ^ 2) ∂G) ^ 2) := by
  have hc := integral_inv_quad_pos (G := G)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < m * t * ∫ x, 1 / (3 + 2 * x ^ 2) ∂G := by positivity
  have hsub : {w : Fin m → ℝ | t < |mEst w|} ⊆
      {w | m * t * (∫ x, 1 / (3 + 2 * x ^ 2) ∂G) ≤
          |∑ j, Real.arctan (w j - t) - m * ∫ x, Real.arctan (x - t) ∂G|} ∪
      {w | m * t * (∫ x, 1 / (3 + 2 * x ^ 2) ∂G) ≤
          |∑ j, Real.arctan (w j - -t) - m * ∫ x, Real.arctan (x - -t) ∂G|} := by
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw
    rcases lt_abs.1 hw with h | h
    · left
      have h1 := atScore_pos_of_lt_mEst hm w h
      have h2 := integral_arctan_sub_le hG ht0.le ht1
      unfold atScore at h1
      simp only [Set.mem_ofPred_eq]
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith
    · right
      have h1 := atScore_nonpos_of_mEst_lt hm w (t := -t) (by linarith)
      have h2 := integral_arctan_add_ge hG ht0.le ht1
      unfold atScore at h1
      simp only [Set.mem_ofPred_eq]
      rw [abs_of_nonpos (by nlinarith)]
      nlinarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul]
  gcongr
  · refine (cheb_sum (memLp_arctan_comp t) m hpos).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact integral_arctan_sq_le t
  · refine (cheb_sum (memLp_arctan_comp (-t)) m hpos).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact integral_arctan_sq_le (-t)

/-- The arctan M-estimator is `√m`-consistent: `√m |mEst w|` is bounded in probability. -/
private lemma mEst_tight {G : Measure ℝ} [IsProbabilityMeasure G] (hG : G.map (fun x => -x) = G)
    {δ : ℝ} (hδ : 0 < δ) : ∃ M : ℝ, 0 < M ∧ ∀ᶠ m : ℕ in atTop,
      (Measure.pi fun _ : Fin m => G) {w | M ≤ Real.sqrt m * |mEst w|} ≤ ENNReal.ofReal δ := by
  obtain ⟨c, hc_def⟩ : ∃ c, c = ∫ x, 1 / (3 + 2 * x ^ 2) ∂G := ⟨_, rfl⟩
  have hc : 0 < c := hc_def ▸ integral_inv_quad_pos
  refine ⟨2 * Real.pi / (c * Real.sqrt δ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop ⌈(Real.pi / (c * Real.sqrt δ)) ^ 2⌉₊] with m hm1 hm2
  have hm : 0 < m := hm1
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hsq : 0 < Real.sqrt m := Real.sqrt_pos.2 hmr
  set M := 2 * Real.pi / (c * Real.sqrt δ) with hM
  have hMpos : 0 < M := by positivity
  set t := M / (2 * Real.sqrt m) with ht
  have htpos : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    have h2 : (Real.pi / (c * Real.sqrt δ)) ^ 2 ≤ m :=
      (Nat.le_ceil _).trans (by exact_mod_cast hm2)
    have h3 : Real.pi / (c * Real.sqrt δ) ≤ Real.sqrt m :=
      Real.le_sqrt_of_sq_le h2
    rw [ht, hM, div_le_one (by positivity)]
    have : 2 * Real.pi / (c * Real.sqrt δ) = 2 * (Real.pi / (c * Real.sqrt δ)) := by ring
    rw [this]
    linarith
  have hsub : {w : Fin m → ℝ | M ≤ Real.sqrt m * |mEst w|} ⊆ {w | t < |mEst w|} := by
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw ⊢
    rw [ht, div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg (mEst w)]
  refine (measure_mono hsub).trans ((mEst_tail hG hm htpos ht1).trans ?_)
  rw [← hc_def]
  have hval : m * (Real.pi ^ 2 / 4) / (m * t * c) ^ 2 = δ / 4 := by
    rw [ht, hM]
    have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
    have h1 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hmr.le
    have h2 : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
    field_simp
    rw [h1, h2]
    ring
  rw [hval, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- `φ` is an odd `C²` function with compact support, bounded together with its first two
derivatives by `B`. -/
private def Bnd (φ : ℝ → ℝ) (B : ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧ (∀ x, φ (-x) = -φ x) ∧
    ∀ x, |φ x| ≤ B ∧ |deriv φ x| ≤ B ∧ |deriv (deriv φ) x| ≤ B

private lemma Bnd.mono {φ : ℝ → ℝ} {B B' : ℝ} (h : Bnd φ B) (hB : B ≤ B') : Bnd φ B' :=
  ⟨h.1, h.2.1, h.2.2.1, fun x => ⟨(h.2.2.2 x).1.trans hB, (h.2.2.2 x).2.1.trans hB,
    (h.2.2.2 x).2.2.trans hB⟩⟩

private lemma bnd_zero {B : ℝ} (hB : 0 ≤ B) : Bnd 0 B :=
  ⟨contDiff_const, HasCompactSupport.zero, fun x => by simp, fun x => by simp [hB]⟩

/-- A smooth cutoff, equal to `1` on `[-(R+1), R+1]` and vanishing outside `(-(R+2), R+2)`. -/
private noncomputable def cutoff (R : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨R + 1, R + 2, by positivity, by linarith⟩

private lemma cutoff_eq_one {R : ℕ} {x : ℝ} (h : |x| ≤ R + 1) : (cutoff R : ℝ → ℝ) x = 1 :=
  (cutoff R).one_of_mem_closedBall (by simpa [cutoff, Metric.mem_closedBall, Real.dist_eq] using h)

private lemma cutoff_eq_zero {R : ℕ} {x : ℝ} (h : (R : ℝ) + 2 ≤ |x|) :
    (cutoff R : ℝ → ℝ) x = 0 := by
  by_contra hne
  have := (cutoff R).support_eq ▸ (Function.mem_support.2 hne)
  simp [cutoff, Metric.mem_ball] at this
  linarith

/-- A rational polynomial times a cutoff. -/
private noncomputable def candBase (p : ℕ × Polynomial ℚ) (x : ℝ) : ℝ :=
  Polynomial.aeval x p.2 * cutoff p.1 x

/-- The odd part of `candBase p`: the candidate score functions. -/
private noncomputable def cand (p : ℕ × Polynomial ℚ) (x : ℝ) : ℝ :=
  (candBase p x - candBase p (-x)) / 2

private lemma contDiff_candBase (p : ℕ × Polynomial ℚ) : ContDiff ℝ 2 (candBase p) :=
  (Polynomial.contDiff_aeval p.2 2).mul (cutoff p.1).contDiff

private lemma contDiff_cand (p : ℕ × Polynomial ℚ) : ContDiff ℝ 2 (cand p) :=
  ((contDiff_candBase p).sub ((contDiff_candBase p).comp contDiff_neg)).div_const 2

private lemma hasCompactSupport_candBase (p : ℕ × Polynomial ℚ) :
    HasCompactSupport (candBase p) := by
  have : candBase p = (fun x => Polynomial.aeval x p.2) * (cutoff p.1 : ℝ → ℝ) := rfl
  rw [this]
  exact (cutoff p.1).hasCompactSupport.mul_left

private lemma hasCompactSupport_cand (p : ℕ × Polynomial ℚ) : HasCompactSupport (cand p) := by
  have h1 := hasCompactSupport_candBase p
  have h2 : HasCompactSupport (fun x => candBase p (-x)) := h1.comp_homeomorph (Homeomorph.neg ℝ)
  refine (h1.sub h2).mono fun x hx => ?_
  simp only [Function.mem_support, cand, Pi.sub_apply] at hx ⊢
  intro h
  apply hx
  rw [h]
  simp

private lemma cand_odd (p : ℕ × Polynomial ℚ) (x : ℝ) : cand p (-x) = -cand p x := by
  unfold cand
  rw [neg_neg]
  ring

private lemma exists_bnd_cand (p : ℕ × Polynomial ℚ) : ∃ B : ℝ, Bnd (cand p) B := by
  have hc := contDiff_cand p
  have hs := hasCompactSupport_cand p
  have hd1 : ContDiff ℝ 1 (deriv (cand p)) := hc.deriv'
  obtain ⟨C0, hC0⟩ := hc.continuous.bounded_above_of_compact_support hs
  obtain ⟨C1, hC1⟩ := hd1.continuous.bounded_above_of_compact_support hs.deriv
  obtain ⟨C2, hC2⟩ := (hd1.continuous_deriv le_rfl).bounded_above_of_compact_support
    hs.deriv.deriv
  refine ⟨max C0 (max C1 C2), hc, hs, cand_odd p, fun x => ⟨?_, ?_, ?_⟩⟩
  · exact (Real.norm_eq_abs _ ▸ hC0 x).trans (le_max_left _ _)
  · exact (Real.norm_eq_abs _ ▸ hC1 x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (Real.norm_eq_abs _ ▸ hC2 x).trans ((le_max_right _ _).trans (le_max_right _ _))

private lemma integral_sq_le_of_eLpNorm_le {G : Measure ℝ} {u : ℝ → ℝ} (hu : MemLp u 2 G) {r : ℝ}
    (hr : 0 ≤ r) (h : eLpNorm u 2 G ≤ ENNReal.ofReal r) : ∫ x, u x ^ 2 ∂G ≤ r ^ 2 := by
  rw [hu.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.ofReal_le_ofReal_iff hr] at h
  have h2 : (∫ x, ‖u x‖ ^ (2 : ℝ) ∂G) = ∫ x, u x ^ 2 ∂G := by
    congr 1
    ext x
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  simp only [ENNReal.toReal_ofNat] at h
  rw [h2] at h
  have hnn : 0 ≤ ∫ x, u x ^ 2 ∂G := integral_nonneg fun x => sq_nonneg _
  calc ∫ x, u x ^ 2 ∂G = ((∫ x, u x ^ 2 ∂G) ^ (2 : ℝ)⁻¹) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
        norm_num
    _ ≤ r ^ 2 := by gcongr

private lemma exists_ratPoly_near (P : Polynomial ℝ) (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Polynomial ℚ, ∀ x ∈ Set.Icc (-L) L, |Polynomial.aeval x q - P.eval x| < ε := by
  obtain ⟨d, hd⟩ : ∃ d, d = P.natDegree := ⟨_, rfl⟩
  have hCpos : 0 < 2 * ((d + 1 : ℝ) * (|L| + 1) ^ d) := by positivity
  have hr : ∀ i : ℕ, ∃ r : ℚ, |(r : ℝ) - P.coeff i| < ε / (2 * ((d + 1 : ℝ) * (|L| + 1) ^ d)) :=
    fun i => by
      have hq := div_pos hε hCpos
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show P.coeff i - ε / (2 * ((d + 1 : ℝ) *
        (|L| + 1) ^ d)) < P.coeff i + ε / (2 * ((d + 1 : ℝ) * (|L| + 1) ^ d)) by linarith)
      exact ⟨r, abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩⟩
  choose r hr using hr
  refine ⟨∑ i ∈ Finset.range (d + 1), Polynomial.C (r i) * Polynomial.X ^ i, fun x hx => ?_⟩
  have hx' : |x| ≤ |L| + 1 := by
    rw [abs_le]
    obtain ⟨h1, h2⟩ := hx
    constructor <;> cases abs_cases L <;> linarith
  rw [Polynomial.eval_eq_sum_range, ← hd]
  simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, eq_ratCast]
  rw [← Finset.sum_sub_distrib]
  calc |∑ i ∈ Finset.range (d + 1), ((r i : ℝ) * x ^ i - P.coeff i * x ^ i)|
      ≤ ∑ i ∈ Finset.range (d + 1), |(r i : ℝ) * x ^ i - P.coeff i * x ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (d + 1),
          ε / (2 * ((d + 1 : ℝ) * (|L| + 1) ^ d)) * (|L| + 1) ^ d := by
        gcongr with i hi
        rw [← sub_mul, abs_mul, abs_pow]
        have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        gcongr
        · exact (hr i).le
        · calc |x| ^ i ≤ (|L| + 1) ^ i := by gcongr
            _ ≤ (|L| + 1) ^ d := pow_le_pow_right₀ (by linarith [abs_nonneg L]) hi'
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
        push_cast
        ring
    _ < ε := by linarith

private lemma integral_oddPart_sq_le {G : Measure ℝ}
    (hG : G.map (fun x => -x) = G) {ψ u : ℝ → ℝ} (hodd : ∀ x, ψ (-x) = -ψ x)
    (hu : MemLp u 2 G) (hψ : MemLp ψ 2 G) :
    ∫ x, ((u x - u (-x)) / 2 - ψ x) ^ 2 ∂G ≤ ∫ x, (u x - ψ x) ^ 2 ∂G := by
  have hmp : MeasurePreserving (fun x : ℝ => -x) G G := ⟨measurable_neg, hG⟩
  have hun : MemLp (fun x => u (-x)) 2 G := hu.comp_measurePreserving hmp
  have hψn : MemLp (fun x => ψ (-x)) 2 G := hψ.comp_measurePreserving hmp
  have hpt : ∀ x, ((u x - u (-x)) / 2 - ψ x) ^ 2 ≤
      ((u x - ψ x) ^ 2 + (u (-x) - ψ (-x)) ^ 2) / 2 := by
    intro x
    rw [hodd x]
    nlinarith [sq_nonneg (u x - ψ x + (u (-x) + ψ x))]
  have hi1 : Integrable (fun x => ((u x - u (-x)) / 2 - ψ x) ^ 2) G := by
    have hm : MemLp (fun x => (1 / 2 : ℝ) * (u x - u (-x)) - ψ x) 2 G :=
      ((hu.sub hun).const_mul (1 / 2 : ℝ)).sub hψ
    have e : (fun x => ((u x - u (-x)) / 2 - ψ x) ^ 2) =
        fun x => ((1 / 2 : ℝ) * (u x - u (-x)) - ψ x) ^ 2 := by
      ext x
      ring
    rw [e]
    exact hm.integrable_sq
  have hi2 : Integrable (fun x => (u x - ψ x) ^ 2) G := (hu.sub hψ).integrable_sq
  have hi3 : Integrable (fun x => (u (-x) - ψ (-x)) ^ 2) G := (hun.sub hψn).integrable_sq
  have hsym : ∫ x, (u (-x) - ψ (-x)) ^ 2 ∂G = ∫ x, (u x - ψ x) ^ 2 ∂G :=
    integral_comp_neg_of_symm hG (fun x => (u x - ψ x) ^ 2)
  calc ∫ x, ((u x - u (-x)) / 2 - ψ x) ^ 2 ∂G
      ≤ ∫ x, ((u x - ψ x) ^ 2 + (u (-x) - ψ (-x)) ^ 2) / 2 ∂G :=
        integral_mono hi1 ((hi2.add hi3).div_const 2) hpt
    _ = ((∫ x, (u x - ψ x) ^ 2 ∂G) + ∫ x, (u (-x) - ψ (-x)) ^ 2 ∂G) / 2 := by
        rw [integral_div, integral_add hi2 hi3]
    _ = ∫ x, (u x - ψ x) ^ 2 ∂G := by rw [hsym]; ring

/-- The candidates are dense in the odd part of `L²(G)` for every symmetric law `G`. -/
private lemma cand_dense {G : Measure ℝ} [IsProbabilityMeasure G] (hG : G.map (fun x => -x) = G)
    {ψ : ℝ → ℝ} (hodd : ∀ x, ψ (-x) = -ψ x) (hψ : MemLp ψ 2 G) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ p : ℕ × Polynomial ℚ, ∫ x, (cand p x - ψ x) ^ 2 ∂G < ζ := by
  obtain ⟨η, hη, hηζ⟩ : ∃ η > 0, 4 * η ^ 2 < ζ :=
    ⟨Real.sqrt ζ / 4, by positivity, by nlinarith [Real.sq_sqrt hζ.le]⟩
  obtain ⟨f, hfc, hfψ, hfcont, hfmem⟩ := hψ.exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofNat_ne_top (ε := ENNReal.ofReal η) (by positivity)
  have h1 : ∫ x, (ψ x - f x) ^ 2 ∂G ≤ η ^ 2 :=
    integral_sq_le_of_eLpNorm_le (hψ.sub hfmem) hη.le hfψ
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ x, (R : ℝ) < |x| → f x = 0 := by
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hfc.isCompact.isBounded
    obtain ⟨R, hR⟩ := exists_nat_ge r
    refine ⟨R, fun x hx => image_eq_zero_of_notMem_tsupport fun hmem => ?_⟩
    have := hr hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    linarith
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-((R : ℝ) + 2)) (R + 2) f
    hfcont.continuousOn (η / 2) (by positivity)
  obtain ⟨q, hq⟩ := exists_ratPoly_near P ((R : ℝ) + 2) (half_pos hη)
  have hsup : ∀ x, |candBase (R, q) x - f x| ≤ η := by
    intro x
    by_cases hx : |x| ≤ R + 2
    · have hxI : x ∈ Set.Icc (-((R : ℝ) + 2)) (R + 2) := abs_le.1 hx
      have e1 := hP x hxI
      have e2 := hq x hxI
      have hc0 := (cutoff R).nonneg (x := x)
      have hc1 := (cutoff R).le_one (x := x)
      by_cases hxR : |x| ≤ R + 1
      · simp only [candBase, cutoff_eq_one hxR, mul_one]
        calc |Polynomial.aeval x q - f x|
            ≤ |Polynomial.aeval x q - P.eval x| + |P.eval x - f x| := abs_sub_le _ _ _
          _ ≤ η := by linarith
      · have hf0 : f x = 0 := hR x (by linarith)
        simp only [candBase, hf0, sub_zero, abs_mul, abs_of_nonneg hc0]
        have : |Polynomial.aeval x q| ≤ |Polynomial.aeval x q - P.eval x| + |P.eval x - f x| := by
          have := abs_sub_le (Polynomial.aeval x q) (P.eval x) (f x)
          rw [hf0, sub_zero, sub_zero] at this
          rw [hf0, sub_zero]
          exact this
        calc |Polynomial.aeval x q| * (cutoff R : ℝ → ℝ) x ≤ |Polynomial.aeval x q| * 1 := by
              gcongr
          _ ≤ η := by linarith
    · have hf0 : f x = 0 := hR x (by linarith)
      simp [candBase, cutoff_eq_zero (R := R) (x := x) (by linarith), hf0, hη.le]
  have hcbmem : MemLp (candBase (R, q)) 2 G :=
    (contDiff_candBase _).continuous.memLp_of_hasCompactSupport (hasCompactSupport_candBase _)
  have h2 : ∫ x, (candBase (R, q) x - f x) ^ 2 ∂G ≤ η ^ 2 := by
    calc ∫ x, (candBase (R, q) x - f x) ^ 2 ∂G ≤ ∫ _x, η ^ 2 ∂G :=
          integral_mono (hcbmem.sub hfmem).integrable_sq (integrable_const _) fun x => by
            have := hsup x
            have h0 := abs_nonneg (candBase (R, q) x - f x)
            nlinarith [sq_abs (candBase (R, q) x - f x)]
      _ = η ^ 2 := by simp
  have h3 : ∫ x, (candBase (R, q) x - ψ x) ^ 2 ∂G ≤ 4 * η ^ 2 := by
    have hpt : ∀ x, (candBase (R, q) x - ψ x) ^ 2 ≤
        2 * (candBase (R, q) x - f x) ^ 2 + 2 * (ψ x - f x) ^ 2 := fun x => by
      nlinarith [sq_nonneg (candBase (R, q) x - f x + (ψ x - f x))]
    have hA : Integrable (fun x => 2 * (candBase (R, q) x - f x) ^ 2) G :=
      (hcbmem.sub hfmem).integrable_sq.const_mul 2
    have hB : Integrable (fun x => 2 * (ψ x - f x) ^ 2) G :=
      (hψ.sub hfmem).integrable_sq.const_mul 2
    calc ∫ x, (candBase (R, q) x - ψ x) ^ 2 ∂G
        ≤ ∫ x, (2 * (candBase (R, q) x - f x) ^ 2 + 2 * (ψ x - f x) ^ 2) ∂G :=
          integral_mono (hcbmem.sub hψ).integrable_sq (hA.add hB) hpt
      _ = 2 * ∫ x, (candBase (R, q) x - f x) ^ 2 ∂G + 2 * ∫ x, (ψ x - f x) ^ 2 ∂G := by
          rw [integral_add hA hB, integral_const_mul, integral_const_mul]
      _ ≤ 4 * η ^ 2 := by linarith
  have h4 := integral_oddPart_sq_le hG hodd hcbmem hψ
  exact ⟨(R, q), (h4.trans h3).trans_lt hηζ⟩

/-- An enumeration of the candidate indices. -/
private noncomputable def candIdx : ℕ → ℕ × Polynomial ℚ :=
  Classical.choose (exists_surjective_nat (ℕ × Polynomial ℚ))

private lemma candIdx_surj : Function.Surjective candIdx :=
  Classical.choose_spec (exists_surjective_nat (ℕ × Polynomial ℚ))

open Classical in
/-- The `k`-th score function: a candidate, kept only once its bound is at most `k + 1`. -/
private noncomputable def fam (k : ℕ) : ℝ → ℝ :=
  if Bnd (cand (candIdx k.unpair.1)) (k + 1) then cand (candIdx k.unpair.1) else 0

private lemma bnd_fam (k : ℕ) : Bnd (fam k) (k + 1) := by
  unfold fam
  split_ifs with h
  · exact h
  · exact bnd_zero (by positivity)

private lemma exists_fam_eq (p : ℕ × Polynomial ℚ) : ∃ k, fam k = cand p := by
  obtain ⟨i, hi⟩ := candIdx_surj p
  obtain ⟨B, hB⟩ := exists_bnd_cand p
  obtain ⟨j, hj⟩ := exists_nat_ge B
  refine ⟨Nat.pair i j, ?_⟩
  have hk : (Nat.pair i j).unpair.1 = i := by simp [Nat.unpair_pair]
  have hj' : (j : ℝ) ≤ (Nat.pair i j : ℕ) := by exact_mod_cast Nat.right_le_pair i j
  have hb : Bnd (cand (candIdx (Nat.pair i j).unpair.1)) ((Nat.pair i j : ℕ) + 1 : ℝ) := by
    rw [hk, hi]
    exact hB.mono (by linarith)
  unfold fam
  rw [ite_eq_left hb, hk, hi]

private lemma fam_dense {G : Measure ℝ} [IsProbabilityMeasure G] (hG : G.map (fun x => -x) = G)
    {ψ : ℝ → ℝ} (hodd : ∀ x, ψ (-x) = -ψ x) (hψ : MemLp ψ 2 G) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ k, ∫ x, (fam k x - ψ x) ^ 2 ∂G < ζ := by
  obtain ⟨p, hp⟩ := cand_dense hG hodd hψ hζ
  obtain ⟨k, hk⟩ := exists_fam_eq p
  exact ⟨k, by rw [hk]; exact hp⟩

/-- A symmetric probability law `G` with a measurable, odd, square-integrable location score `ψ`:
integration by parts `∫ φ' dG = ∫ φ ψ dG` holds for every `C¹` function `φ` with compact
support, and `∫ ψ² dG > 0`. -/
private structure IsLocScore (G : Measure ℝ) (ψ : ℝ → ℝ) : Prop where
  isProb : IsProbabilityMeasure G
  symm : G.map (fun x => -x) = G
  meas : Measurable ψ
  odd : ∀ x, ψ (-x) = -ψ x
  memLp : MemLp ψ 2 G
  ibp : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    ∫ x, deriv φ x ∂G = ∫ x, φ x * ψ x ∂G
  pos : 0 < ∫ x, ψ x ^ 2 ∂G

private lemma Bnd.continuous {φ : ℝ → ℝ} {B : ℝ} (h : Bnd φ B) : Continuous φ := h.1.continuous

private lemma Bnd.differentiable {φ : ℝ → ℝ} {B : ℝ} (h : Bnd φ B) : Differentiable ℝ φ :=
  h.1.differentiable (by norm_num)

private lemma Bnd.contDiff_deriv {φ : ℝ → ℝ} {B : ℝ} (h : Bnd φ B) : ContDiff ℝ 1 (deriv φ) :=
  h.1.deriv'

private lemma Bnd.continuous_deriv {φ : ℝ → ℝ} {B : ℝ} (h : Bnd φ B) : Continuous (deriv φ) :=
  h.contDiff_deriv.continuous

private lemma Bnd.differentiable_deriv {φ : ℝ → ℝ} {B : ℝ} (h : Bnd φ B) :
    Differentiable ℝ (deriv φ) :=
  h.contDiff_deriv.differentiable one_ne_zero

private lemma Bnd.abs_le {φ : ℝ → ℝ} {B : ℝ} (h : Bnd φ B) (x : ℝ) : |φ x| ≤ B := (h.2.2.2 x).1

private lemma Bnd.abs_deriv_le {φ : ℝ → ℝ} {B : ℝ} (h : Bnd φ B) (x : ℝ) : |deriv φ x| ≤ B :=
  (h.2.2.2 x).2.1

private lemma Bnd.abs_deriv2_le {φ : ℝ → ℝ} {B : ℝ} (h : Bnd φ B) (x : ℝ) :
    |deriv (deriv φ) x| ≤ B :=
  (h.2.2.2 x).2.2

private lemma Bnd.lip {φ : ℝ → ℝ} {B : ℝ} (h : Bnd φ B) (x y : ℝ) : |φ x - φ y| ≤ B * |x - y| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ) (s := Set.univ)
    (fun z _ => h.differentiable z) (fun z _ => by rw [Real.norm_eq_abs]; exact h.abs_deriv_le z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using this

private lemma Bnd.lip_deriv {φ : ℝ → ℝ} {B : ℝ} (h : Bnd φ B) (x y : ℝ) :
    |deriv φ x - deriv φ y| ≤ B * |x - y| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv φ) (s := Set.univ)
    (fun z _ => h.differentiable_deriv z)
    (fun z _ => by rw [Real.norm_eq_abs]; exact h.abs_deriv2_le z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using this

private lemma Bnd.taylor {φ : ℝ → ℝ} {B : ℝ} (h : Bnd φ B) (y t : ℝ) :
    |φ (y - t) - φ y + t * deriv φ y| ≤ B * t ^ 2 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h.abs_le 0)
  let F : ℝ → ℝ := fun s => φ (y - s) + s * deriv φ y
  have hF : ∀ s, HasDerivAt F (deriv φ y - deriv φ (y - s)) s := by
    intro s
    have h1 : HasDerivAt (fun s => φ (y - s)) (deriv φ (y - s) * (-1)) s :=
      (h.differentiable (y - s)).hasDerivAt.comp s ((hasDerivAt_id s).const_sub y)
    have h2 : HasDerivAt (fun s : ℝ => s * deriv φ y) (1 * deriv φ y) s :=
      (hasDerivAt_id s).mul_const (deriv φ y)
    convert h1.add h2 using 1
    ring
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := F) (s := Set.uIcc 0 t) (C := B * |t|)
    (fun s _ => (hF s).differentiableAt) (fun s hs => by
      rw [(hF s).deriv, Real.norm_eq_abs]
      refine (h.lip_deriv _ _).trans ?_
      have : |y - (y - s)| = |s| := by ring_nf
      rw [this]
      exact mul_le_mul_of_nonneg_left (by simpa using Set.abs_sub_left_of_mem_uIcc hs) hB)
    (convex_uIcc 0 t) Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [F, sub_zero, zero_mul, add_zero, Real.norm_eq_abs] at this
  calc |φ (y - t) - φ y + t * deriv φ y| = |φ (y - t) + t * deriv φ y - φ y| := by ring_nf
    _ ≤ B * |t| * |t| := this
    _ = B * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

private lemma IsLocScore.memLp_bnd {G : Measure ℝ} {ψ : ℝ → ℝ} (hG : IsLocScore G ψ)
    {φ : ℝ → ℝ} {B : ℝ} (h : Bnd φ B) :
    MemLp φ 2 G := by
  have := hG.isProb
  exact MemLp.of_bound h.continuous.aestronglyMeasurable B (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact h.abs_le x)

private lemma IsLocScore.memLp_deriv_bnd {G : Measure ℝ} {ψ : ℝ → ℝ} (hG : IsLocScore G ψ)
    {φ : ℝ → ℝ} {B : ℝ} (h : Bnd φ B) :
    MemLp (deriv φ) 2 G := by
  have := hG.isProb
  exact MemLp.of_bound h.continuous_deriv.aestronglyMeasurable B (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact h.abs_deriv_le x)

private lemma IsLocScore.integral_psi {G : Measure ℝ} {ψ : ℝ → ℝ} (hG : IsLocScore G ψ) :
    ∫ x, ψ x ∂G = 0 :=
  integral_eq_zero_of_odd hG.symm hG.odd

private lemma IsLocScore.integral_bnd {G : Measure ℝ} {ψ : ℝ → ℝ} (hG : IsLocScore G ψ)
    {φ : ℝ → ℝ} {B : ℝ} (h : Bnd φ B) :
    ∫ x, φ x ∂G = 0 :=
  integral_eq_zero_of_odd hG.symm h.2.2.1

private lemma IsLocScore.integral_deriv_bnd {G : Measure ℝ} {ψ : ℝ → ℝ} (hG : IsLocScore G ψ)
    {φ : ℝ → ℝ} {B : ℝ} (h : Bnd φ B) :
    ∫ x, deriv φ x ∂G = ∫ x, φ x * ψ x ∂G :=
  hG.ibp φ (h.1.of_le (by norm_num)) h.2.1

private lemma IsLocScore.crit_eq {G : Measure ℝ} {ψ : ℝ → ℝ} (hG : IsLocScore G ψ)
    {φ : ℝ → ℝ} {B : ℝ} (h : Bnd φ B) :
    ∫ x, (φ x ^ 2 - 2 * deriv φ x) ∂G = ∫ x, (φ x - ψ x) ^ 2 ∂G - ∫ x, ψ x ^ 2 ∂G := by
  have := hG.isProb
  have hφ := hG.memLp_bnd h
  have hd := hG.memLp_deriv_bnd h
  have hψ := hG.memLp
  have I1 : Integrable (fun x => φ x ^ 2) G := hφ.integrable_sq
  have I2 : Integrable (fun x => 2 * (φ x * ψ x)) G := (hφ.integrable_mul hψ).const_mul 2
  have I3 : Integrable (fun x => φ x ^ 2 - 2 * (φ x * ψ x)) G := I1.sub I2
  have I4 : Integrable (fun x => ψ x ^ 2) G := hψ.integrable_sq
  have I5 : Integrable (fun x => 2 * deriv φ x) G := (hd.integrable one_le_two).const_mul 2
  have e : (fun x => (φ x - ψ x) ^ 2) = fun x => (φ x ^ 2 - 2 * (φ x * ψ x)) + ψ x ^ 2 := by
    ext x
    ring
  rw [e, integral_add I3 I4, integral_sub I1 I2, integral_sub I1 I5, integral_const_mul,
    integral_const_mul, hG.integral_deriv_bnd h]
  ring

private lemma abs_mul_le_amgm (a b l : ℝ) (hl : 0 < l) :
    |a * b| ≤ a ^ 2 / (2 * l) + l * b ^ 2 / 2 := by
  rw [abs_mul, div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity),
    ← sq_abs a, ← sq_abs b]
  nlinarith [sq_nonneg (|a| - l * |b|)]

private lemma IsLocScore.abs_integral_deriv_sub_le {G : Measure ℝ} {ψ : ℝ → ℝ}
    (hG : IsLocScore G ψ) {φ : ℝ → ℝ} {B : ℝ}
    (h : Bnd φ B) {l : ℝ} (hl : 0 < l) :
    |∫ x, deriv φ x ∂G - ∫ x, ψ x ^ 2 ∂G| ≤
      (∫ x, (φ x - ψ x) ^ 2 ∂G) / (2 * l) + l * (∫ x, ψ x ^ 2 ∂G) / 2 := by
  have hφ := hG.memLp_bnd h
  have hψ := hG.memLp
  have I1 : Integrable (fun x => φ x * ψ x) G := hφ.integrable_mul hψ
  have I2 : Integrable (fun x => ψ x ^ 2) G := hψ.integrable_sq
  have hprod : Integrable (fun x => (φ x - ψ x) * ψ x) G := (hφ.sub hψ).integrable_mul hψ
  have e : ∫ x, deriv φ x ∂G - ∫ x, ψ x ^ 2 ∂G = ∫ x, (φ x - ψ x) * ψ x ∂G := by
    rw [hG.integral_deriv_bnd h, ← integral_sub I1 I2]
    congr 1
    ext x
    ring
  rw [e]
  have J1 : Integrable (fun x => (φ x - ψ x) ^ 2 / (2 * l)) G :=
    (hφ.sub hψ).integrable_sq.div_const _
  have J2 : Integrable (fun x => l * ψ x ^ 2 / 2) G := (I2.const_mul l).div_const 2
  calc |∫ x, (φ x - ψ x) * ψ x ∂G| ≤ ∫ x, |(φ x - ψ x) * ψ x| ∂G := abs_integral_le_integral_abs
    _ ≤ ∫ x, ((φ x - ψ x) ^ 2 / (2 * l) + l * ψ x ^ 2 / 2) ∂G :=
        integral_mono hprod.abs (J1.add J2) fun x => abs_mul_le_amgm _ _ l hl
    _ = (∫ x, (φ x - ψ x) ^ 2 ∂G) / (2 * l) + l * (∫ x, ψ x ^ 2 ∂G) / 2 := by
        rw [integral_add J1 J2, integral_div, integral_div, integral_const_mul]

/-- Chebyshev for a centred normalized sum `∑ h (w j) / √m`. -/
private lemma cheb_norm {G' : Measure ℝ} [IsProbabilityMeasure G'] {h : ℝ → ℝ} (hh : MemLp h 2 G')
    (h0 : ∫ x, h x ∂G' = 0) (m : ℕ) {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin m => G') {w | c ≤ |(∑ j, h (w j)) / Real.sqrt m|} ≤
      ENNReal.ofReal ((∫ x, h x ^ 2 ∂G') / c ^ 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_div, abs_zero, CharP.cast_eq_zero,
      Real.sqrt_zero]
    have : {_w : Fin 0 → ℝ | c ≤ 0} = ∅ := by
      ext w
      simp [not_le.2 hc]
    rw [this, measure_empty]
    exact bot_le
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hmr
  have hsub : {w : Fin m → ℝ | c ≤ |(∑ j, h (w j)) / Real.sqrt m|} =
      {w | c * Real.sqrt m ≤ |∑ j, h (w j) - m * ∫ x, h x ∂G'|} := by
    ext w
    simp only [Set.mem_ofPred_eq, h0, mul_zero, sub_zero, abs_div, abs_of_pos hs]
    rw [le_div_iff₀ hs]
  rw [hsub]
  refine (cheb_sum hh m (by positivity)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [mul_pow, Real.sq_sqrt hmr.le]
  field_simp

/-- Chebyshev for a sample mean `∑ h (w j) / m`. -/
private lemma cheb_mean {G' : Measure ℝ} [IsProbabilityMeasure G'] {h : ℝ → ℝ} (hh : MemLp h 2 G')
    {m : ℕ} (hm : 0 < m) {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin m => G') {w | c ≤ |(∑ j, h (w j)) / m - ∫ x, h x ∂G'|} ≤
      ENNReal.ofReal ((∫ x, h x ^ 2 ∂G') / (m * c ^ 2)) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hsub : {w : Fin m → ℝ | c ≤ |(∑ j, h (w j)) / m - ∫ x, h x ∂G'|} =
      {w | m * c ≤ |∑ j, h (w j) - m * ∫ x, h x ∂G'|} := by
    ext w
    simp only [Set.mem_ofPred_eq]
    have : (∑ j, h (w j)) / m - ∫ x, h x ∂G' = (∑ j, h (w j) - m * ∫ x, h x ∂G') / m := by
      field_simp
    rw [this, abs_div, abs_of_pos hmr, le_div_iff₀ hmr, mul_comm]
  rw [hsub]
  refine (cheb_sum hh m (by positivity)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  field_simp

/-- The one-step Newton correction of the arctan M-estimator with score `φ`. -/
private noncomputable def oneStep {m : ℕ} (φ : ℝ → ℝ) (w : Fin m → ℝ) : ℝ :=
  mEst w + (∑ j, φ (w j - mEst w)) / ∑ j, deriv φ (w j - mEst w)

private lemma oneStep_add {m : ℕ} (hm : 0 < m) (φ : ℝ → ℝ) (w : Fin m → ℝ) (c : ℝ) :
    oneStep φ (fun j => w j + c) = oneStep φ w + c := by
  unfold oneStep
  rw [mEst_add hm]
  have e : ∀ j, w j + c - (mEst w + c) = w j - mEst w := fun j => by ring
  simp_rw [e]
  ring

private lemma measurable_oneStep {m : ℕ} {φ : ℝ → ℝ} (h1 : Measurable φ) :
    Measurable (oneStep φ : (Fin m → ℝ) → ℝ) := by
  have hm := measurable_mEst m
  unfold oneStep
  fun_prop

/-- The deterministic estimate behind the one-step expansion. -/
private lemma oneStep_algebra {I M ε : ℝ} (hI : 0 < I) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ η > 0, ∀ τ Sφ Sψ d₀ r₁ r₂ : ℝ, |τ| ≤ M → |Sψ| ≤ M → |Sφ - Sψ| ≤ η → |d₀ - I| ≤ η →
      |r₁| ≤ η → |r₂| ≤ η → |τ * r₂| ≤ η →
      |τ + (Sφ - τ * d₀ + r₁) / (d₀ + r₂) - Sψ / I| < ε := by
  set K := 2 * (3 * I + 2 * M) with hK
  have hKpos : 0 < K := by positivity
  refine ⟨min (I / 4) (ε * I ^ 2 / (K + 1)), by positivity, ?_⟩
  intro τ Sφ Sψ d₀ r₁ r₂ hτ hSψ hS hd hr₁ hr₂ hτr
  set η := min (I / 4) (ε * I ^ 2 / (K + 1)) with hη
  have hη1 : η ≤ I / 4 := min_le_left _ _
  have hη2 : η ≤ ε * I ^ 2 / (K + 1) := min_le_right _ _
  have hη0 : 0 ≤ η := by positivity
  set d := d₀ + r₂ with hd_def
  have hdI : |d - I| ≤ 2 * η := by
    calc |d - I| = |(d₀ - I) + r₂| := by rw [hd_def]; ring_nf
      _ ≤ |d₀ - I| + |r₂| := abs_add_le _ _
      _ ≤ 2 * η := by linarith
  have hdpos : I / 2 ≤ d := by
    have := (abs_le.1 hdI).1
    linarith
  have hd0 : 0 < d := by linarith
  set e := Sφ - Sψ + τ * r₂ + r₁ with he
  have he3 : |e| ≤ 3 * η := by
    calc |e| ≤ |Sφ - Sψ| + |τ * r₂| + |r₁| := by
          rw [he]
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 3 * η := by linarith
  have key : τ + (Sφ - τ * d₀ + r₁) / d - Sψ / I = (I * e + (I - d) * Sψ) / (d * I) := by
    field_simp
    rw [he, hd_def]
    ring
  rw [key, abs_div, abs_of_pos (mul_pos hd0 hI)]
  have hnum : |I * e + (I - d) * Sψ| ≤ I * (3 * η) + 2 * η * M := by
    calc |I * e + (I - d) * Sψ| ≤ |I * e| + |(I - d) * Sψ| := abs_add_le _ _
      _ = I * |e| + |d - I| * |Sψ| := by
          rw [abs_mul, abs_mul, abs_of_pos hI, abs_sub_comm]
      _ ≤ I * (3 * η) + 2 * η * M := by
          gcongr
  have hden : I / 2 * I ≤ d * I := by gcongr
  rw [div_lt_iff₀ (mul_pos hd0 hI)]
  calc |I * e + (I - d) * Sψ| ≤ I * (3 * η) + 2 * η * M := hnum
    _ = η * K / 2 := by rw [hK]; ring
    _ ≤ ε * I ^ 2 / (K + 1) * K / 2 := by gcongr
    _ < ε * (I / 2 * I) := by
        rw [div_mul_eq_mul_div, div_div, div_lt_iff₀ (by positivity)]
        nlinarith [mul_pos hε (pow_pos hI 2)]
    _ ≤ ε * (d * I) := by gcongr

private lemma sqrt_mul_oneStep_eq {m : ℕ} (hm : 0 < m) (φ : ℝ → ℝ) (w : Fin m → ℝ) :
    Real.sqrt m * oneStep φ w = Real.sqrt m * mEst w +
      ((∑ j, φ (w j - mEst w)) / Real.sqrt m) / ((∑ j, deriv φ (w j - mEst w)) / m) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hmr
  unfold oneStep
  rw [mul_add]
  congr 1
  rcases eq_or_ne (∑ j, deriv φ (w j - mEst w)) 0 with hD | hD
  · simp [hD]
  · have hss : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hmr.le
    rw [div_div_div_eq, eq_div_iff (mul_ne_zero hs.ne' hD)]
    field_simp
    linear_combination (∑ j, φ (w j - mEst w)) * hss

/-- **Uniform error bound for the one-step estimator.** For scores `φ` close to `ψ` in `L²(G)`
with bounds `B` growing like `√m` at most, `√m · oneStep φ` is close to the efficient linear
statistic `∑ ψ (w j) / (I √m)` with high probability. -/
private lemma oneStep_bound {G : Measure ℝ} {ψ : ℝ → ℝ} (hG : IsLocScore G ψ) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) :
    ∃ ζ > 0, ∃ c > 0, ∀ᶠ m : ℕ in atTop, ∀ (φ : ℝ → ℝ) (B : ℝ), Bnd φ B → 1 ≤ B →
      B ^ 2 ≤ c * m → ∫ x, (φ x - ψ x) ^ 2 ∂G < ζ →
      (Measure.pi fun _ : Fin m => G) {w | ε ≤ |Real.sqrt m * oneStep φ w -
        (∑ j, ψ (w j)) / ((∫ x, ψ x ^ 2 ∂G) * Real.sqrt m)|} ≤ ENNReal.ofReal δ := by
  have := hG.isProb
  obtain ⟨I, hI_def⟩ : ∃ I, I = ∫ x, ψ x ^ 2 ∂G := ⟨_, rfl⟩
  have hI : 0 < I := hI_def ▸ hG.pos
  rw [← hI_def]
  obtain ⟨M₁, hM₁, hM₁ev⟩ := mEst_tight hG.symm (show 0 < δ / 4 by positivity)
  obtain ⟨M, hM_def⟩ : ∃ M, M = max (max M₁ (Real.sqrt (4 * I / δ))) 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := hM_def ▸ le_max_right _ _
  have hMM₁ : M₁ ≤ M := hM_def ▸ (le_max_left _ _).trans' (le_max_left _ _)
  have hMs : Real.sqrt (4 * I / δ) ≤ M := hM_def ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := by linarith
  have hIM : I / M ^ 2 ≤ δ / 4 := by
    have h1 : 4 * I / δ ≤ M ^ 2 := by
      calc 4 * I / δ = Real.sqrt (4 * I / δ) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ M ^ 2 := by gcongr
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hδ] at h1
    nlinarith
  obtain ⟨η, hη, halg⟩ := oneStep_algebra hI hM0 hε
  refine ⟨min (δ * η ^ 2 / 4) (η ^ 2 / (4 * I)), by positivity,
    min (δ * η ^ 2 / 16) (η ^ 2 / M ^ 4), by positivity, ?_⟩
  filter_upwards [hM₁ev, eventually_ge_atTop 1] with m hm₁ hm1
  intro φ B hφ hB1 hBc hζ
  have hm : 0 < m := hm1
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hmr
  have hss : Real.sqrt m ^ 2 = m := Real.sq_sqrt hmr.le
  have hζ1 : ∫ x, (φ x - ψ x) ^ 2 ∂G < δ * η ^ 2 / 4 := hζ.trans_le (min_le_left _ _)
  have hζ2 : ∫ x, (φ x - ψ x) ^ 2 ∂G < η ^ 2 / (4 * I) := hζ.trans_le (min_le_right _ _)
  have hc1 : B ^ 2 ≤ δ * η ^ 2 / 16 * m := hBc.trans (by gcongr; exact min_le_left _ _)
  have hc2 : B ^ 2 ≤ η ^ 2 / M ^ 4 * m := hBc.trans (by gcongr; exact min_le_right _ _)
  have hB0 : 0 ≤ B := by linarith
  have hBM : B * M ^ 2 / Real.sqrt m ≤ η := by
    rw [div_le_iff₀ hs]
    have h1 : (B * M ^ 2) ^ 2 ≤ (η * Real.sqrt m) ^ 2 := by
      rw [mul_pow, mul_pow, hss, ← pow_mul]
      have hM4 : 0 < M ^ 4 := by positivity
      calc B ^ 2 * M ^ (2 * 2) = B ^ 2 * M ^ 4 := by norm_num
        _ ≤ η ^ 2 / M ^ 4 * m * M ^ 4 := by gcongr
        _ = η ^ 2 * m := by field_simp
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
  have hdI : |∫ x, deriv φ x ∂G - I| ≤ η / 2 := by
    have := hG.abs_integral_deriv_sub_le hφ (l := η / (2 * I)) (by positivity)
    rw [← hI_def] at this
    refine this.trans ?_
    have e1 : (∫ x, (φ x - ψ x) ^ 2 ∂G) / (2 * (η / (2 * I))) ≤ η / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : η / 4 * (2 * (η / (2 * I))) = η ^ 2 / (4 * I) := by field_simp
      rw [this]
      exact hζ2.le
    have e2 : η / (2 * I) * I / 2 = η / 4 := by field_simp; norm_num
    linarith
  -- the four bad events
  have hP1 : (Measure.pi fun _ : Fin m => G) {w | M ≤ Real.sqrt m * |mEst w|} ≤
      ENNReal.ofReal (δ / 4) :=
    (measure_mono (show {w : Fin m → ℝ | M ≤ Real.sqrt m * |mEst w|} ⊆
      {w | M₁ ≤ Real.sqrt m * |mEst w|} from fun w hw => hMM₁.trans hw)).trans hm₁
  have hP2 : (Measure.pi fun _ : Fin m => G) {w | M ≤ |(∑ j, ψ (w j)) / Real.sqrt m|} ≤
      ENNReal.ofReal (δ / 4) := by
    refine (cheb_norm hG.memLp hG.integral_psi m (by linarith)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [← hI_def]
    exact hIM
  have hφψ : MemLp (fun x => φ x - ψ x) 2 G := (hG.memLp_bnd hφ).sub hG.memLp
  have hP3 : (Measure.pi fun _ : Fin m => G)
      {w | η ≤ |(∑ j, (φ (w j) - ψ (w j))) / Real.sqrt m|} ≤ ENNReal.ofReal (δ / 4) := by
    have h0 : ∫ x, (φ x - ψ x) ∂G = 0 := by
      rw [integral_sub ((hG.memLp_bnd hφ).integrable one_le_two)
        (hG.memLp.integrable one_le_two), hG.integral_bnd hφ, hG.integral_psi, sub_zero]
    refine (cheb_norm hφψ h0 m hη).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ (by positivity)]
    calc ∫ x, (φ x - ψ x) ^ 2 ∂G ≤ δ * η ^ 2 / 4 := hζ1.le
      _ = δ / 4 * η ^ 2 := by ring
  have hP4 : (Measure.pi fun _ : Fin m => G)
      {w | η / 2 ≤ |(∑ j, deriv φ (w j)) / m - ∫ x, deriv φ x ∂G|} ≤ ENNReal.ofReal (δ / 4) := by
    refine (cheb_mean (hG.memLp_deriv_bnd hφ) hm (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hint : ∫ x, deriv φ x ^ 2 ∂G ≤ B ^ 2 := by
      calc ∫ x, deriv φ x ^ 2 ∂G ≤ ∫ _x, B ^ 2 ∂G :=
            integral_mono (hG.memLp_deriv_bnd hφ).integrable_sq (integrable_const _) fun x => by
              have := hφ.abs_deriv_le x
              nlinarith [sq_abs (deriv φ x), abs_nonneg (deriv φ x)]
        _ = B ^ 2 := by simp
    rw [div_le_iff₀ (by positivity)]
    calc ∫ x, deriv φ x ^ 2 ∂G ≤ B ^ 2 := hint
      _ ≤ δ * η ^ 2 / 16 * m := hc1
      _ = δ / 4 * (m * (η / 2) ^ 2) := by ring
  -- the deterministic inclusion
  have hsub : {w : Fin m → ℝ | ε ≤ |Real.sqrt m * oneStep φ w -
        (∑ j, ψ (w j)) / (I * Real.sqrt m)|} ⊆
      {w | M ≤ Real.sqrt m * |mEst w|} ∪ {w | M ≤ |(∑ j, ψ (w j)) / Real.sqrt m|} ∪
        {w | η ≤ |(∑ j, (φ (w j) - ψ (w j))) / Real.sqrt m|} ∪
        {w | η / 2 ≤ |(∑ j, deriv φ (w j)) / m - ∫ x, deriv φ x ∂G|} := by
    intro w hw
    by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot hw
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hnot
    refine absurd hw (not_le.2 ?_)
    obtain ⟨t, ht⟩ : ∃ t, t = mEst w := ⟨_, rfl⟩
    rw [← ht] at h1
    -- the Taylor and Lipschitz remainders
    have hT : |∑ j, (φ (w j - t) - φ (w j) + t * deriv φ (w j))| ≤ m * (B * t ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => hφ.taylor (w j) t).trans ?_
      simp
    have hL : |∑ j, (deriv φ (w j - t) - deriv φ (w j))| ≤ m * (B * |t|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hj : ∀ j, |deriv φ (w j - t) - deriv φ (w j)| ≤ B * |t| := fun j => by
        have := hφ.lip_deriv (w j - t) (w j)
        rwa [show w j - t - w j = -t by ring, abs_neg] at this
      refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
      simp
    have hτ : |Real.sqrt m * t| ≤ M := by
      rw [abs_mul, abs_of_pos hs]
      exact h1.le
    have hr1 : |(∑ j, (φ (w j - t) - φ (w j) + t * deriv φ (w j))) / Real.sqrt m| ≤ η := by
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
      refine hT.trans ?_
      have : m * (B * t ^ 2) = B * (Real.sqrt m * t) ^ 2 := by rw [mul_pow, hss]; ring
      rw [this]
      have hτ2 : (Real.sqrt m * t) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hτ 2
      calc B * (Real.sqrt m * t) ^ 2 ≤ B * M ^ 2 := by gcongr
        _ ≤ η * Real.sqrt m := by rwa [div_le_iff₀ hs] at hBM
    have hr2 : |(∑ j, (deriv φ (w j - t) - deriv φ (w j))) / m| ≤ B * M / Real.sqrt m := by
      rw [abs_div, abs_of_pos hmr, div_le_div_iff₀ hmr hs]
      refine (mul_le_mul_of_nonneg_right hL hs.le).trans ?_
      have : m * (B * |t|) * Real.sqrt m = B * (Real.sqrt m * |t|) * m := by
        rw [← hss]; ring
      rw [this]
      gcongr
    have hBMle : B * M / Real.sqrt m ≤ η := by
      refine le_trans ?_ hBM
      gcongr
      nlinarith
    have hτr2 : |Real.sqrt m * t * ((∑ j, (deriv φ (w j - t) - deriv φ (w j))) / m)| ≤ η := by
      rw [abs_mul]
      calc |Real.sqrt m * t| * |(∑ j, (deriv φ (w j - t) - deriv φ (w j))) / m|
          ≤ M * (B * M / Real.sqrt m) := by gcongr
        _ = B * M ^ 2 / Real.sqrt m := by ring
        _ ≤ η := hBM
    have hd₀ : |(∑ j, deriv φ (w j)) / m - I| ≤ η := by
      calc |(∑ j, deriv φ (w j)) / m - I|
          = |((∑ j, deriv φ (w j)) / m - ∫ x, deriv φ x ∂G) + (∫ x, deriv φ x ∂G - I)| := by
            ring_nf
        _ ≤ |(∑ j, deriv φ (w j)) / m - ∫ x, deriv φ x ∂G| + |∫ x, deriv φ x ∂G - I| :=
            abs_add_le _ _
        _ ≤ η := by linarith
    have hSS : |(∑ j, φ (w j)) / Real.sqrt m - (∑ j, ψ (w j)) / Real.sqrt m| ≤ η := by
      rw [← sub_div, ← Finset.sum_sub_distrib]
      exact h3.le
    have key := halg (Real.sqrt m * t) ((∑ j, φ (w j)) / Real.sqrt m)
      ((∑ j, ψ (w j)) / Real.sqrt m) ((∑ j, deriv φ (w j)) / m)
      ((∑ j, (φ (w j - t) - φ (w j) + t * deriv φ (w j))) / Real.sqrt m)
      ((∑ j, (deriv φ (w j - t) - deriv φ (w j))) / m) hτ h2.le hSS hd₀ hr1
      (hr2.trans hBMle) hτr2
    have e1 : (∑ j, φ (w j)) / Real.sqrt m - Real.sqrt m * t * ((∑ j, deriv φ (w j)) / m) +
        (∑ j, (φ (w j - t) - φ (w j) + t * deriv φ (w j))) / Real.sqrt m =
        (∑ j, φ (w j - t)) / Real.sqrt m := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      field_simp
      rw [hss]
      ring
    have e2 : (∑ j, deriv φ (w j)) / m + (∑ j, (deriv φ (w j - t) - deriv φ (w j))) / m =
        (∑ j, deriv φ (w j - t)) / m := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [e1, e2] at key
    rw [sqrt_mul_oneStep_eq hm φ w, ← ht]
    have e3 : (∑ j, ψ (w j)) / (I * Real.sqrt m) = (∑ j, ψ (w j)) / Real.sqrt m / I := by
      rw [div_div, mul_comm]
    rw [e3]
    exact key
  refine (measure_mono hsub).trans ?_
  calc _ ≤ (Measure.pi fun _ : Fin m => G) ({w | M ≤ Real.sqrt m * |mEst w|} ∪
          {w | M ≤ |(∑ j, ψ (w j)) / Real.sqrt m|} ∪
          {w | η ≤ |(∑ j, (φ (w j) - ψ (w j))) / Real.sqrt m|}) +
        (Measure.pi fun _ : Fin m => G)
          {w | η / 2 ≤ |(∑ j, deriv φ (w j)) / m - ∫ x, deriv φ x ∂G|} := measure_union_le _ _
    _ ≤ (Measure.pi fun _ : Fin m => G) ({w | M ≤ Real.sqrt m * |mEst w|} ∪
          {w | M ≤ |(∑ j, ψ (w j)) / Real.sqrt m|}) +
        (Measure.pi fun _ : Fin m => G)
          {w | η ≤ |(∑ j, (φ (w j) - ψ (w j))) / Real.sqrt m|} +
        (Measure.pi fun _ : Fin m => G)
          {w | η / 2 ≤ |(∑ j, deriv φ (w j)) / m - ∫ x, deriv φ x ∂G|} := by
        gcongr
        exact measure_union_le _ _
    _ ≤ (Measure.pi fun _ : Fin m => G) {w | M ≤ Real.sqrt m * |mEst w|} +
        (Measure.pi fun _ : Fin m => G) {w | M ≤ |(∑ j, ψ (w j)) / Real.sqrt m|} +
        (Measure.pi fun _ : Fin m => G)
          {w | η ≤ |(∑ j, (φ (w j) - ψ (w j))) / Real.sqrt m|} +
        (Measure.pi fun _ : Fin m => G)
          {w | η / 2 ≤ |(∑ j, deriv φ (w j)) / m - ∫ x, deriv φ x ∂G|} := by
        gcongr
        exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) +
        ENNReal.ofReal (δ / 4) := by gcongr
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-- The empirical score-matching criterion of `fam k` on the residuals of a sample about its
arctan M-estimator. Evaluated at the observations themselves, its mean under `G` is
`∫ (fam k - ψ)² dG - ∫ ψ² dG` (`IsLocScore.crit_eq`). -/
private noncomputable def critC {m : ℕ} (k : ℕ) (w : Fin m → ℝ) : ℝ :=
  (∑ j, (fam k (w j - mEst w) ^ 2 - 2 * deriv (fam k) (w j - mEst w))) / m

private lemma exists_sel (K : ℕ) {m : ℕ} (w : Fin m → ℝ) :
    ∃ j, j ≤ K ∧ ∀ i ≤ K, critC j w ≤ critC i w := by
  obtain ⟨j, hj, hmin⟩ := (Finset.range (K + 1)).exists_min_image (fun i => critC i w)
    ⟨0, by simp⟩
  exact ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), fun i hi =>
    hmin i (Finset.mem_range.2 (Nat.lt_succ_iff.2 hi))⟩

open Classical in
/-- The selected index: the first minimizer of the criterion over `k ≤ K`. -/
private noncomputable def sel {m : ℕ} (K : ℕ) (w : Fin m → ℝ) : ℕ := Nat.find (exists_sel K w)

private lemma sel_le (K : ℕ) {m : ℕ} (w : Fin m → ℝ) : sel K w ≤ K := by
  classical
  exact (Nat.find_spec (exists_sel K w)).1

private lemma sel_min (K : ℕ) {m : ℕ} (w : Fin m → ℝ) {i : ℕ} (hi : i ≤ K) :
    critC (sel K w) w ≤ critC i w := by
  classical
  exact (Nat.find_spec (exists_sel K w)).2 i hi

private lemma measurable_critC {m : ℕ} (k : ℕ) : Measurable (critC k : (Fin m → ℝ) → ℝ) := by
  have hm := measurable_mEst m
  have h1 := (bnd_fam k).continuous.measurable
  unfold critC
  fun_prop

private lemma measurable_sel {m : ℕ} (K : ℕ) : Measurable (sel K : (Fin m → ℝ) → ℕ) := by
  classical
  refine measurable_find (fun w => exists_sel K w) fun k => ?_
  have : {w : Fin m → ℝ | k ≤ K ∧ ∀ i ≤ K, critC k w ≤ critC i w} =
      {_w | k ≤ K} ∩ ⋂ i ∈ Finset.range (K + 1), {w | critC k w ≤ critC i w} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range,
      Nat.lt_succ_iff]
  rw [this]
  exact (MeasurableSet.const _).inter (Finset.measurableSet_biInter _ fun i _ =>
    measurableSet_le (measurable_critC k) (measurable_critC i))

private lemma critC_add {m : ℕ} (hm : 0 < m) (k : ℕ) (w : Fin m → ℝ) (c : ℝ) :
    critC k (fun j => w j + c) = critC k w := by
  unfold critC
  rw [mEst_add hm]
  have e : ∀ j, w j + c - (mEst w + c) = w j - mEst w := fun j => by ring
  simp_rw [e]

private lemma sel_add {m : ℕ} (hm : 0 < m) (K : ℕ) (w : Fin m → ℝ) (c : ℝ) :
    sel K (fun j => w j + c) = sel K w := by
  classical
  apply le_antisymm
  · refine Nat.find_min' _ ⟨sel_le K w, fun i hi => ?_⟩
    rw [critC_add hm, critC_add hm]
    exact sel_min K w hi
  · refine Nat.find_min' _ ⟨sel_le K _, fun i hi => ?_⟩
    rw [← critC_add hm (sel K (fun j => w j + c)) w c, ← critC_add hm i w c]
    exact sel_min K _ hi

private lemma bnd_crit_lip {φ : ℝ → ℝ} {B : ℝ} (h : Bnd φ B) (hB : 1 ≤ B) (y t : ℝ) :
    |(φ (y - t) ^ 2 - 2 * deriv φ (y - t)) - (φ y ^ 2 - 2 * deriv φ y)| ≤ 4 * B ^ 2 * |t| := by
  have h1 := h.lip (y - t) y
  have h2 := h.lip_deriv (y - t) y
  have h3 := h.abs_le (y - t)
  have h4 := h.abs_le y
  rw [show y - t - y = -t by ring, abs_neg] at h1 h2
  have e : (φ (y - t) ^ 2 - 2 * deriv φ (y - t)) - (φ y ^ 2 - 2 * deriv φ y) =
      (φ (y - t) - φ y) * (φ (y - t) + φ y) - 2 * (deriv φ (y - t) - deriv φ y) := by ring
  rw [e]
  calc |(φ (y - t) - φ y) * (φ (y - t) + φ y) - 2 * (deriv φ (y - t) - deriv φ y)|
      ≤ |φ (y - t) - φ y| * |φ (y - t) + φ y| + 2 * |deriv φ (y - t) - deriv φ y| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_two]
    _ ≤ B * |t| * (2 * B) + 2 * (B * |t|) := by
        gcongr
        exact (abs_add_le _ _).trans (by linarith)
    _ ≤ 4 * B ^ 2 * |t| := by
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hB) (show (0 : ℝ) ≤ B by linarith))
          (abs_nonneg t)]

private lemma bnd_crit_sq_le {φ : ℝ → ℝ} {B : ℝ} (h : Bnd φ B) (hB : 1 ≤ B) (y : ℝ) :
    (φ y ^ 2 - 2 * deriv φ y) ^ 2 ≤ 9 * B ^ 4 := by
  have h3 := h.abs_le y
  have h4 := h.abs_deriv_le y
  have hb : |φ y ^ 2 - 2 * deriv φ y| ≤ 3 * B ^ 2 := by
    calc |φ y ^ 2 - 2 * deriv φ y| ≤ |φ y ^ 2| + |2 * deriv φ y| := abs_sub _ _
      _ = |φ y| ^ 2 + 2 * |deriv φ y| := by rw [abs_pow, abs_mul, abs_two]
      _ ≤ B ^ 2 + 2 * B := by gcongr
      _ ≤ 3 * B ^ 2 := by nlinarith
  have := abs_nonneg (φ y ^ 2 - 2 * deriv φ y)
  nlinarith [sq_abs (φ y ^ 2 - 2 * deriv φ y)]

/-- Uniform deviation of the criterion over `k ≤ K`, for `K` growing slowly with the sample. -/
private lemma crit_unif {G : Measure ℝ} {ψ : ℝ → ℝ} (hG : IsLocScore G ψ) {η δ : ℝ} (hη : 0 < η)
    (hδ : 0 < δ) : ∃ c > 0, ∀ᶠ a : ℕ in atTop, ∀ K : ℕ, ((K : ℝ) + 1) ^ 5 ≤ c * a →
      (Measure.pi fun _ : Fin a => G)
        {w | ∃ k ≤ K, η ≤ |critC k w - ∫ x, (fam k x ^ 2 - 2 * deriv (fam k) x) ∂G|} ≤
        ENNReal.ofReal δ := by
  have := hG.isProb
  obtain ⟨M, hM, hMev⟩ := mEst_tight hG.symm (show 0 < δ / 2 by positivity)
  refine ⟨min (η ^ 2 / (64 * M ^ 2)) (δ * η ^ 2 / 72), by positivity, ?_⟩
  filter_upwards [hMev, eventually_ge_atTop 1] with a ha ha1 K hK
  have hapos : 0 < a := ha1
  have har : (0 : ℝ) < a := by exact_mod_cast hapos
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 har
  have hK1 : (1 : ℝ) ≤ K + 1 := by linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]
  have hK5 : ((K : ℝ) + 1) ^ 4 ≤ ((K : ℝ) + 1) ^ 5 :=
    pow_le_pow_right₀ hK1 (by norm_num)
  have hc1 : ((K : ℝ) + 1) ^ 5 ≤ η ^ 2 / (64 * M ^ 2) * a :=
    hK.trans (by gcongr; exact min_le_left _ _)
  have hc2 : ((K : ℝ) + 1) ^ 5 ≤ δ * η ^ 2 / 72 * a :=
    hK.trans (by gcongr; exact min_le_right _ _)
  have hpert : 4 * ((K : ℝ) + 1) ^ 2 * M / Real.sqrt a ≤ η / 2 := by
    rw [div_le_iff₀ hs]
    have h1 : (4 * ((K : ℝ) + 1) ^ 2 * M) ^ 2 ≤ (η / 2 * Real.sqrt a) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt har.le, ← pow_mul]
      calc (4 : ℝ) ^ 2 * ((K : ℝ) + 1) ^ (2 * 2) * M ^ 2
          = 16 * M ^ 2 * ((K : ℝ) + 1) ^ 4 := by ring
        _ ≤ 16 * M ^ 2 * (η ^ 2 / (64 * M ^ 2) * a) := by gcongr; exact hK5.trans hc1
        _ = (η / 2) ^ 2 * a := by field_simp; ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
  have hsub : {w : Fin a → ℝ | ∃ k ≤ K,
        η ≤ |critC k w - ∫ x, (fam k x ^ 2 - 2 * deriv (fam k) x) ∂G|} ⊆
      {w | M ≤ Real.sqrt a * |mEst w|} ∪ ⋃ k ∈ Finset.range (K + 1),
        {w : Fin a → ℝ | η / 2 ≤ |(∑ j, (fam k (w j) ^ 2 - 2 * deriv (fam k) (w j))) / (a : ℝ) -
          ∫ x, (fam k x ^ 2 - 2 * deriv (fam k) x) ∂G|} := by
    intro w ⟨k, hk, hw⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, not_or,
      not_exists, not_le] at hnot
    obtain ⟨h1, h2⟩ := hnot
    have h2k := h2 k (Nat.lt_succ_iff.2 hk)
    have hB : Bnd (fam k) (k + 1) := bnd_fam k
    have hkK : ((k : ℝ) + 1) ≤ K + 1 := by exact_mod_cast Nat.succ_le_succ hk
    have hk1 : (1 : ℝ) ≤ k + 1 := by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have hpt : ∀ j, |(fam k (w j - mEst w) ^ 2 - 2 * deriv (fam k) (w j - mEst w)) -
        (fam k (w j) ^ 2 - 2 * deriv (fam k) (w j))| ≤ 4 * ((K : ℝ) + 1) ^ 2 * |mEst w| :=
      fun j => (bnd_crit_lip hB hk1 (w j) (mEst w)).trans (by gcongr)
    have hdiff : |critC k w - (∑ j, (fam k (w j) ^ 2 - 2 * deriv (fam k) (w j))) / a| ≤
        η / 2 := by
      unfold critC
      rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos har, div_le_iff₀ har]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => hpt j).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmE : |mEst w| ≤ M / Real.sqrt a := by
        rw [le_div_iff₀ hs, mul_comm]
        exact h1.le
      calc (a : ℝ) * (4 * ((K : ℝ) + 1) ^ 2 * |mEst w|)
          ≤ a * (4 * ((K : ℝ) + 1) ^ 2 * (M / Real.sqrt a)) := by gcongr
        _ = 4 * ((K : ℝ) + 1) ^ 2 * M / Real.sqrt a * a := by ring
        _ ≤ η / 2 * a := by gcongr
    have := abs_sub_le (critC k w) ((∑ j, (fam k (w j) ^ 2 - 2 * deriv (fam k) (w j))) / a)
      (∫ x, (fam k x ^ 2 - 2 * deriv (fam k) x) ∂G)
    linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have hU : (Measure.pi fun _ : Fin a => G) (⋃ k ∈ Finset.range (K + 1),
        {w : Fin a → ℝ | η / 2 ≤ |(∑ j, (fam k (w j) ^ 2 - 2 * deriv (fam k) (w j))) / (a : ℝ) -
          ∫ x, (fam k x ^ 2 - 2 * deriv (fam k) x) ∂G|}) ≤ ENNReal.ofReal (δ / 2) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range (K + 1), (Measure.pi fun _ : Fin a => G)
        {w : Fin a → ℝ | η / 2 ≤ |(∑ j, (fam k (w j) ^ 2 - 2 * deriv (fam k) (w j))) / (a : ℝ) -
          ∫ x, (fam k x ^ 2 - 2 * deriv (fam k) x) ∂G|} ≤
        ENNReal.ofReal (9 * ((K : ℝ) + 1) ^ 4 / (a * (η / 2) ^ 2)) := by
      intro k hk
      have hB : Bnd (fam k) (k + 1) := bnd_fam k
      have hk1 : (1 : ℝ) ≤ k + 1 := by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
      have hkK : ((k : ℝ) + 1) ≤ K + 1 := by
        exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      have hmem : MemLp (fun x => fam k x ^ 2 - 2 * deriv (fam k) x) 2 G := by
        refine MemLp.of_bound (by
          have := (bnd_fam k).continuous; have := (bnd_fam k).continuous_deriv
          fun_prop) (3 * ((k : ℝ) + 1) ^ 2) (ae_of_all _ fun x => ?_)
        have := bnd_crit_sq_le hB hk1 x
        rw [Real.norm_eq_abs]
        nlinarith [sq_abs (fam k x ^ 2 - 2 * deriv (fam k) x),
          abs_nonneg (fam k x ^ 2 - 2 * deriv (fam k) x)]
      refine (cheb_mean hmem hapos (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr
      calc ∫ x, (fam k x ^ 2 - 2 * deriv (fam k) x) ^ 2 ∂G ≤ ∫ _x, 9 * ((k : ℝ) + 1) ^ 4 ∂G :=
            integral_mono hmem.integrable_sq (integrable_const _) fun x =>
              bnd_crit_sq_le hB hk1 x
        _ = 9 * ((k : ℝ) + 1) ^ 4 := by simp
        _ ≤ 9 * ((K : ℝ) + 1) ^ 4 := by gcongr
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ (by positivity)] at *
    push_cast
    have : ((K : ℝ) + 1) * (9 * ((K : ℝ) + 1) ^ 4 / (a * (η / 2) ^ 2)) =
        36 * ((K : ℝ) + 1) ^ 5 / (a * η ^ 2) := by field_simp; ring
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  calc (Measure.pi fun _ : Fin a => G) {w | M ≤ Real.sqrt a * |mEst w|} +
        (Measure.pi fun _ : Fin a => G) (⋃ k ∈ Finset.range (K + 1),
          {w : Fin a → ℝ | η / 2 ≤ |(∑ j, (fam k (w j) ^ 2 - 2 * deriv (fam k) (w j))) / (a : ℝ) -
            ∫ x, (fam k x ^ 2 - 2 * deriv (fam k) x) ∂G|})
      ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add ha hU
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

private lemma pow_le_c_mul {K a : ℕ} {c : ℝ} (hc : 0 < c) (haK : ((K : ℝ) + 1) ^ 6 ≤ a)
    (hKc : ⌈1 / c⌉₊ ≤ K) {e : ℕ} (he : e ≤ 5) : ((K : ℝ) + 1) ^ e ≤ c * a := by
  have hK1 : (1 : ℝ) ≤ K + 1 := by linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]
  have h1 : 1 / c ≤ K := (Nat.le_ceil _).trans (by exact_mod_cast hKc)
  have h2 : 1 ≤ c * (K + 1) := by
    rw [div_le_iff₀ hc] at h1
    nlinarith
  calc ((K : ℝ) + 1) ^ e ≤ ((K : ℝ) + 1) ^ 5 := pow_le_pow_right₀ hK1 he
    _ ≤ c * (K + 1) * ((K : ℝ) + 1) ^ 5 := le_mul_of_one_le_left (by positivity) h2
    _ = c * ((K : ℝ) + 1) ^ 6 := by ring
    _ ≤ c * a := by gcongr

private lemma tendsto_of_pow_six_le {a K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (haK : ∀ n, ((K n : ℝ) + 1) ^ 6 ≤ a n) : Tendsto a atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) hK
  have h1 : (1 : ℝ) ≤ K n + 1 := by linarith [((K n).cast_nonneg : (0 : ℝ) ≤ K n)]
  have : (K n : ℝ) ≤ a n := by
    calc (K n : ℝ) ≤ K n + 1 := by linarith
      _ = ((K n : ℝ) + 1) ^ 1 := (pow_one _).symm
      _ ≤ ((K n : ℝ) + 1) ^ 6 := pow_le_pow_right₀ h1 (by norm_num)
      _ ≤ a n := haK n
  exact_mod_cast this

/-- **Consistency of the selection.** The selected score is `L²(G)`-close to `ψ` with
probability tending to one. -/
private lemma sel_consistent {G : Measure ℝ} {ψ : ℝ → ℝ} (hG : IsLocScore G ψ) {a K : ℕ → ℕ}
    (hK : Tendsto K atTop atTop) (haK : ∀ n, ((K n : ℝ) + 1) ^ 6 ≤ a n) {ζ δ : ℝ}
    (hζ : 0 < ζ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (Measure.pi fun _ : Fin (a n) => G)
      {w | ζ ≤ ∫ x, (fam (sel (K n) w) x - ψ x) ^ 2 ∂G} ≤ ENNReal.ofReal δ := by
  have := hG.isProb
  obtain ⟨k₀, hk₀⟩ := fam_dense hG.symm hG.odd hG.memLp (show 0 < ζ / 2 by positivity)
  obtain ⟨c, hc, hcev⟩ := crit_unif hG (show 0 < ζ / 8 by positivity) hδ
  have ha := tendsto_of_pow_six_le hK haK
  filter_upwards [ha.eventually hcev, hK.eventually_ge_atTop k₀,
    hK.eventually_ge_atTop ⌈1 / c⌉₊] with n hn hk₀n hKc
  refine (measure_mono ?_).trans (hn (K n) (pow_le_c_mul hc (haK n) hKc le_rfl))
  intro w hw
  by_contra hnot
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hnot hw
  have h1 := hnot (sel (K n) w) (sel_le _ _)
  have h2 := hnot k₀ hk₀n
  have h3 := sel_min (K n) w hk₀n
  have e1 := hG.crit_eq (bnd_fam (sel (K n) w))
  have e2 := hG.crit_eq (bnd_fam k₀)
  rw [abs_lt] at h1 h2
  linarith

/-- **The conditional one-step lemma.** Selecting the score on an independent block `A` and
correcting on the block `B`, the one-step estimator is efficient with probability tending to
one, by Fubini over `A`. -/
private lemma key_lemma {G : Measure ℝ} {ψ : ℝ → ℝ} (hG : IsLocScore G ψ) {a b K : ℕ → ℕ}
    (hK : Tendsto K atTop atTop) (haK : ∀ n, ((K n : ℝ) + 1) ^ 6 ≤ a n)
    (hab : ∀ᶠ n in atTop, a n ≤ b n) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ((Measure.pi fun _ : Fin (a n) => G).prod (Measure.pi fun _ : Fin (b n) => G))
      {p | ε ≤ |Real.sqrt (b n) * oneStep (fam (sel (K n) p.1)) p.2 -
        (∑ j, ψ (p.2 j)) / ((∫ x, ψ x ^ 2 ∂G) * Real.sqrt (b n))|} ≤ ENNReal.ofReal δ := by
  have := hG.isProb
  obtain ⟨ζ, hζ, c, hc, hev⟩ := oneStep_bound hG hε (show 0 < δ / 2 by positivity)
  have hb : Tendsto b atTop atTop :=
    tendsto_atTop_mono' _ hab (tendsto_of_pow_six_le hK haK)
  filter_upwards [hb.eventually hev, sel_consistent hG hK haK hζ (show 0 < δ / 2 by positivity),
    hK.eventually_ge_atTop ⌈1 / c⌉₊, hab] with n hn hsel hKc habn
  have hF : Measurable fun p : (Fin (a n) → ℝ) × (Fin (b n) → ℝ) =>
      Real.sqrt (b n) * oneStep (fam (sel (K n) p.1)) p.2 -
        (∑ j, ψ (p.2 j)) / ((∫ x, ψ x ^ 2 ∂G) * Real.sqrt (b n)) := by
    have hmk : ∀ k, Measurable (oneStep (fam k) : (Fin (b n) → ℝ) → ℝ) := fun k =>
      measurable_oneStep (bnd_fam k).continuous.measurable
    have h1 : Measurable fun q : ℕ × (Fin (b n) → ℝ) => oneStep (fam q.1) q.2 :=
      measurable_from_prod_countable_right fun k => hmk k
    have h2 : Measurable fun p : (Fin (a n) → ℝ) × (Fin (b n) → ℝ) => (sel (K n) p.1, p.2) :=
      ((measurable_sel _).comp measurable_fst).prodMk measurable_snd
    have h4 : Measurable fun p : (Fin (a n) → ℝ) × (Fin (b n) → ℝ) => ∑ j, ψ (p.2 j) :=
      Finset.measurable_sum _ fun j _ => hG.meas.comp ((measurable_pi_apply j).comp measurable_snd)
    exact ((h1.comp h2).const_mul _).sub (h4.div_const _)
  have hS : MeasurableSet {p : (Fin (a n) → ℝ) × (Fin (b n) → ℝ) |
      ε ≤ |Real.sqrt (b n) * oneStep (fam (sel (K n) p.1)) p.2 -
        (∑ j, ψ (p.2 j)) / ((∫ x, ψ x ^ 2 ∂G) * Real.sqrt (b n))|} :=
    measurableSet_le measurable_const hF.abs
  rw [Measure.prod_apply hS]
  have hbad : MeasurableSet {w : Fin (a n) → ℝ | ζ ≤ ∫ x, (fam (sel (K n) w) x - ψ x) ^ 2 ∂G} :=
    measurable_sel (K n) (MeasurableSet.of_discrete (s := {k | ζ ≤ ∫ x, (fam k x - ψ x) ^ 2 ∂G}))
  have hpt : ∀ w' : Fin (a n) → ℝ, (Measure.pi fun _ : Fin (b n) => G)
      (Prod.mk w' ⁻¹' {p | ε ≤ |Real.sqrt (b n) * oneStep (fam (sel (K n) p.1)) p.2 -
        (∑ j, ψ (p.2 j)) / ((∫ x, ψ x ^ 2 ∂G) * Real.sqrt (b n))|}) ≤
      {w : Fin (a n) → ℝ | ζ ≤ ∫ x, (fam (sel (K n) w) x - ψ x) ^ 2 ∂G}.indicator 1 w' +
        ENNReal.ofReal (δ / 2) := by
    intro w'
    by_cases hw' : ζ ≤ ∫ x, (fam (sel (K n) w') x - ψ x) ^ 2 ∂G
    · rw [Set.indicator_of_mem (show w' ∈ {w : Fin (a n) → ℝ |
        ζ ≤ ∫ x, (fam (sel (K n) w) x - ψ x) ^ 2 ∂G} from hw')]
      exact prob_le_one.trans le_self_add
    · rw [Set.indicator_of_notMem (show w' ∉ {w : Fin (a n) → ℝ |
        ζ ≤ ∫ x, (fam (sel (K n) w) x - ψ x) ^ 2 ∂G} from hw'), zero_add]
      have hB1 : (1 : ℝ) ≤ sel (K n) w' + 1 := by
        linarith [((sel (K n) w').cast_nonneg : (0 : ℝ) ≤ sel (K n) w')]
      have hsK : ((sel (K n) w' : ℕ) : ℝ) + 1 ≤ K n + 1 := by
        exact_mod_cast Nat.succ_le_succ (sel_le _ _)
      have hBc : ((sel (K n) w' : ℝ) + 1) ^ 2 ≤ c * b n := by
        calc ((sel (K n) w' : ℝ) + 1) ^ 2 ≤ ((K n : ℝ) + 1) ^ 2 := by gcongr
          _ ≤ c * a n := pow_le_c_mul hc (haK n) hKc (by norm_num)
          _ ≤ c * b n := by gcongr
      have := hn _ _ (bnd_fam (sel (K n) w')) hB1 hBc (not_le.1 hw')
      simpa only [Set.preimage_ofPred_eq] using this
  calc ∫⁻ w', (Measure.pi fun _ : Fin (b n) => G)
        (Prod.mk w' ⁻¹' {p | ε ≤ |Real.sqrt (b n) * oneStep (fam (sel (K n) p.1)) p.2 -
          (∑ j, ψ (p.2 j)) / ((∫ x, ψ x ^ 2 ∂G) * Real.sqrt (b n))|})
          ∂(Measure.pi fun _ : Fin (a n) => G)
      ≤ ∫⁻ w', ({w : Fin (a n) → ℝ | ζ ≤ ∫ x, (fam (sel (K n) w) x - ψ x) ^ 2 ∂G}.indicator 1 w'
          + ENNReal.ofReal (δ / 2)) ∂(Measure.pi fun _ : Fin (a n) => G) := lintegral_mono hpt
    _ = (Measure.pi fun _ : Fin (a n) => G)
          {w | ζ ≤ ∫ x, (fam (sel (K n) w) x - ψ x) ^ 2 ∂G} + ENNReal.ofReal (δ / 2) := by
        rw [lintegral_add_left ((measurable_one).indicator hbad), lintegral_indicator_one hbad,
          lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hsel le_rfl
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-- The largest index `K` of the candidate scores searched at sample size `n`: the largest
`K ≤ n` with `(K + 1)¹² ≤ n`, or `0` if there is none. -/
private def kSz (n : ℕ) : ℕ := Nat.findGreatest (fun K => (K + 1) ^ 12 ≤ n) n

/-- The size of the selection block. -/
private def aSz (n : ℕ) : ℕ := (kSz n + 1) ^ 6

/-- The size of the correction block. -/
private def bSz (n : ℕ) : ℕ := n - 2 - aSz n

private lemma tendsto_kSz : Tendsto kSz atTop atTop := by
  refine tendsto_atTop.2 fun K => eventually_atTop.2 ⟨(K + 1) ^ 12, fun n hn => ?_⟩
  refine Nat.le_findGreatest ?_ hn
  calc K ≤ K + 1 := Nat.le_succ K
    _ ≤ (K + 1) ^ 12 := Nat.le_self_pow (by norm_num) _
    _ ≤ n := hn

private lemma aSz_sq_le {n : ℕ} (hn : 1 ≤ n) : aSz n ^ 2 ≤ n := by
  have h := Nat.findGreatest_spec (P := fun K => (K + 1) ^ 12 ≤ n) (m := 0) (Nat.zero_le n)
    (by simpa using hn)
  unfold aSz
  rw [← pow_mul]
  exact h

private lemma one_le_aSz (n : ℕ) : 1 ≤ aSz n := Nat.one_le_pow _ _ (Nat.succ_pos _)

private lemma aSz_cast (n : ℕ) : ((kSz n : ℝ) + 1) ^ 6 ≤ aSz n := by
  unfold aSz
  push_cast
  exact le_rfl

private lemma two_aSz_le {n : ℕ} (hn : 8 ≤ n) : 2 * aSz n + 2 ≤ n := by
  have h1 := aSz_sq_le (n := n) (by omega)
  have h2 := one_le_aSz n
  rcases le_or_gt (aSz n) 3 with h | h
  · omega
  · nlinarith

private lemma tendsto_aSz : Tendsto aSz atTop atTop :=
  tendsto_of_pow_six_le tendsto_kSz aSz_cast

private lemma eventually_aSz_le_bSz : ∀ᶠ n in atTop, aSz n ≤ bSz n := by
  filter_upwards [eventually_ge_atTop 8] with n hn
  have := two_aSz_le hn
  unfold bSz
  omega

private lemma eventually_four_bSz : ∀ᶠ n in atTop, n ≤ 4 * bSz n := by
  filter_upwards [eventually_ge_atTop 8] with n hn
  have h1 := aSz_sq_le (n := n) (by omega)
  have h2 := two_aSz_le hn
  unfold bSz
  rcases le_or_gt (aSz n) 3 with h | h
  · omega
  · have : 4 * aSz n ≤ n := by nlinarith
    omega

private lemma prod_fst_set {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) [IsProbabilityMeasure ν] (S : Set α) :
    (μ.prod ν) {p | p.1 ∈ S} = μ S := by
  have : {p : α × β | p.1 ∈ S} = S ×ˢ Set.univ := by ext; simp
  rw [this, Measure.prod_prod, measure_univ, mul_one]

private lemma prod_snd_set {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    [IsProbabilityMeasure μ] (ν : Measure β) [SFinite ν] (T : Set β) :
    (μ.prod ν) {p | p.2 ∈ T} = ν T := by
  have : {p : α × β | p.2 ∈ T} = Set.univ ×ˢ T := by ext; simp
  rw [this, Measure.prod_prod, measure_univ, one_mul]

/-- A Chebyshev bound for `c · |∑ h / √m|` with a vanishing deterministic factor. -/
private lemma cheb_scaled {G' : Measure ℝ} [IsProbabilityMeasure G'] {h : ℝ → ℝ} (hh : MemLp h 2 G')
    (h0 : ∫ x, h x ∂G' = 0) (m : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    (Measure.pi fun _ : Fin m => G') {w | ε ≤ c * |(∑ j, h (w j)) / Real.sqrt m|} ≤
      ENNReal.ofReal (c ^ 2 * (∫ x, h x ^ 2 ∂G') / ε ^ 2) := by
  have : {w : Fin m → ℝ | ε ≤ c * |(∑ j, h (w j)) / Real.sqrt m|} =
      {w | ε / c ≤ |(∑ j, h (w j)) / Real.sqrt m|} := by
    ext w
    simp only [Set.mem_ofPred_eq]
    rw [div_le_iff₀ hc, mul_comm]
  rw [this]
  refine (cheb_norm hh h0 m (div_pos hε hc)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  field_simp

private lemma decomp_identity (v u sa X A B I : ℝ) (hv : 0 < v) (hu : 0 < u) (hsa : 0 < sa)
    (hI : I ≠ 0) :
    v * X - (A + B) / (I * v) = v / u * (u * X - B / (I * u)) +
      (v ^ 2 - u ^ 2) / (I * u * v) * (B / u) - sa / (I * v) * (A / sa) := by
  field_simp
  ring

private lemma abs_decomp_lt {X E SA SB cA cB r ε : ℝ} (hX : X = r * E + cB * SB - cA * SA)
    (hr0 : 0 ≤ r) (hr : r ≤ 2) (hcA : 0 < cA) (hcB : 0 < cB) (hE : |E| < ε / 6)
    (hB : cB * |SB| < ε / 3) (hA : cA * |SA| < ε / 3) : |X| < ε := by
  rw [hX]
  have h1 : |r * E| ≤ 2 * |E| := by
    rw [abs_mul, abs_of_nonneg hr0]
    exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)
  have h2 : |cB * SB| = cB * |SB| := by rw [abs_mul, abs_of_pos hcB]
  have h3 : |cA * SA| = cA * |SA| := by rw [abs_mul, abs_of_pos hcA]
  calc |r * E + cB * SB - cA * SA| ≤ |r * E| + |cB * SB| + |cA * SA| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε := by linarith

private lemma cB_sq_le {n a b : ℝ} {I : ℝ} (hI : 0 < I) (h8 : 8 ≤ n) (h4b : n ≤ 4 * b)
    (hsq : a ^ 2 ≤ n) (hb : 0 < b) :
    ((2 + a) / (I * Real.sqrt b * Real.sqrt n)) ^ 2 ≤ 40 / (I ^ 2 * n) := by
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hb.le, Real.sq_sqrt (by linarith),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hab2 : (2 + a) ^ 2 ≤ 40 * b := by nlinarith
  calc (2 + a) ^ 2 * (I ^ 2 * n) ≤ 40 * b * (I ^ 2 * n) :=
        mul_le_mul_of_nonneg_right hab2 (by positivity)
    _ = 40 * (I ^ 2 * b * n) := by ring

private lemma cA_sq_le {n a : ℝ} {I : ℝ} (hI : 0 < I) (hn : 0 < n) (hsq : a ^ 2 ≤ n) (ha1 : 1 ≤ a) :
    (Real.sqrt a / (I * Real.sqrt n)) ^ 2 ≤ 1 / (I ^ 2 * a) := by
  rw [div_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hn.le,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg I)]

private lemma small_coef {c I N C δ ε : ℝ} (hI : 0 < I) (hN : 0 < N) (hc : c ^ 2 ≤ C / (I ^ 2 * N))
    (hNC : C * 27 / (δ * ε ^ 2 * I) < N) (hδ : 0 < δ) (hε : 0 < ε) :
    c ^ 2 * I ≤ δ / 3 * (ε / 3) ^ 2 := by
  rw [div_lt_iff₀ (by positivity)] at hNC
  have hIN : 0 < I * N := by positivity
  have h1 : c ^ 2 * (I ^ 2 * N) ≤ C := by rwa [le_div_iff₀ (by positivity)] at hc
  have h2 : c ^ 2 * I * (I * N) ≤ C := by nlinarith
  have h3 : C ≤ δ / 3 * (ε / 3) ^ 2 * (I * N) := by nlinarith
  have h4 : c ^ 2 * I * (I * N) ≤ δ / 3 * (ε / 3) ^ 2 * (I * N) := h2.trans h3
  exact le_of_mul_le_mul_right h4 hIN

private lemma sqrt_ratio_le_two {n b : ℝ} (hb : 0 < b) (h4b : n ≤ 4 * b) :
    Real.sqrt n / Real.sqrt b ≤ 2 := by
  rw [div_le_iff₀ (Real.sqrt_pos.2 hb)]
  have : Real.sqrt n ≤ Real.sqrt (4 * b) := Real.sqrt_le_sqrt h4b
  rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
  linarith

/-- The facts about the block sizes used by the core lemma. -/
private lemma eventually_sizes (N₁ N₂ : ℕ) : ∀ᶠ n in atTop, 8 ≤ n ∧ n ≤ 4 * bSz n ∧
    aSz n ^ 2 ≤ n ∧ 2 * aSz n + 2 ≤ n ∧ N₁ ≤ n ∧ N₂ ≤ aSz n := by
  filter_upwards [eventually_four_bSz, eventually_ge_atTop 8, eventually_ge_atTop N₁,
    tendsto_aSz.eventually_ge_atTop N₂] with n h4b hn8 hnN₁ haN₂
  exact ⟨hn8, h4b, aSz_sq_le (by omega), two_aSz_le hn8, hnN₁, haN₂⟩

private lemma core_incl {ψ : ℝ → ℝ} {I ε : ℝ} (hI : 0 < I) {n : ℕ}
    (hn8 : 8 ≤ n) (h4b : n ≤ 4 * bSz n) (h2a : 2 * aSz n + 2 ≤ n) :
    {p : (Fin (aSz n) → ℝ) × (Fin (bSz n) → ℝ) |
      ε ≤ |Real.sqrt n * oneStep (fam (sel (kSz n) p.1)) p.2 -
        (∑ i, ψ (p.1 i) + ∑ j, ψ (p.2 j)) / (I * Real.sqrt n)|} ⊆
      {p | ε / 6 ≤ |Real.sqrt (bSz n) * oneStep (fam (sel (kSz n) p.1)) p.2 -
        (∑ j, ψ (p.2 j)) / (I * Real.sqrt (bSz n))|} ∪
      {p | p.2 ∈ {w | ε / 3 ≤ ((2 + aSz n) / (I * Real.sqrt (bSz n) * Real.sqrt n)) *
        |(∑ j, ψ (w j)) / Real.sqrt (bSz n)|}} ∪
      {p | p.1 ∈ {w | ε / 3 ≤ (Real.sqrt (aSz n) / (I * Real.sqrt n)) *
        |(∑ i, ψ (w i)) / Real.sqrt (aSz n)|}} := by
  have hbpos : 0 < bSz n := by unfold bSz; omega
  have hbr : (0 : ℝ) < bSz n := by exact_mod_cast hbpos
  have har : (1 : ℝ) ≤ aSz n := by exact_mod_cast one_le_aSz n
  have hnr : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hsb : 0 < Real.sqrt (bSz n) := Real.sqrt_pos.2 hbr
  have hsa : 0 < Real.sqrt (aSz n) := Real.sqrt_pos.2 (by linarith)
  have hnb : (2 : ℝ) + aSz n = Real.sqrt n ^ 2 - Real.sqrt (bSz n) ^ 2 := by
    have h : bSz n + (2 + aSz n) = n := by unfold bSz; omega
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h'
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hbr.le]
    linarith
  have h4br : (n : ℝ) ≤ 4 * bSz n := by exact_mod_cast h4b
  intro p hp
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
  refine absurd hp (not_le.2 (abs_decomp_lt ?_ (div_pos hsn hsb).le
    (sqrt_ratio_le_two hbr h4br) (by positivity) (by positivity) h1 h2 h3))
  rw [hnb]
  exact decomp_identity _ _ _ _ _ _ _ hsn hsb hsa hI.ne'

/-- **The core lemma**: the one-step estimator on the correction block, with the score selected
on the selection block, is efficient for the linear statistic of both blocks. -/
private lemma core_lemma {G : Measure ℝ} {ψ : ℝ → ℝ} (hG : IsLocScore G ψ) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ((Measure.pi fun _ : Fin (aSz n) => G).prod
      (Measure.pi fun _ : Fin (bSz n) => G))
      {p | ε ≤ |Real.sqrt n * oneStep (fam (sel (kSz n) p.1)) p.2 -
        (∑ i, ψ (p.1 i) + ∑ j, ψ (p.2 j)) / ((∫ x, ψ x ^ 2 ∂G) * Real.sqrt n)|} ≤
      ENNReal.ofReal δ := by
  have := hG.isProb
  obtain ⟨I, hI_def⟩ : ∃ I, I = ∫ x, ψ x ^ 2 ∂G := ⟨_, rfl⟩
  have hI : 0 < I := hI_def ▸ hG.pos
  have hkey := key_lemma hG tendsto_kSz aSz_cast eventually_aSz_le_bSz
    (show 0 < ε / 6 by positivity) (show 0 < δ / 3 by positivity)
  rw [← hI_def] at hkey ⊢
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (40 * 27 / (δ * ε ^ 2 * I))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 * 27 / (δ * ε ^ 2 * I))
  filter_upwards [hkey, eventually_sizes N₁ N₂] with n hn hsz
  obtain ⟨hn8, h4b, hsq, h2a, hnN₁, haN₂⟩ := hsz
  have hbpos : 0 < bSz n := by unfold bSz; omega
  have hbr : (0 : ℝ) < bSz n := by exact_mod_cast hbpos
  have har : (1 : ℝ) ≤ aSz n := by exact_mod_cast one_le_aSz n
  have hnr : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hsb : 0 < Real.sqrt (bSz n) := Real.sqrt_pos.2 hbr
  have hsa : 0 < Real.sqrt (aSz n) := Real.sqrt_pos.2 (by linarith)
  have hB : ((Measure.pi fun _ : Fin (aSz n) => G).prod (Measure.pi fun _ : Fin (bSz n) => G))
      {p | p.2 ∈ {w | ε / 3 ≤ ((2 + aSz n) / (I * Real.sqrt (bSz n) * Real.sqrt n)) *
        |(∑ j, ψ (w j)) / Real.sqrt (bSz n)|}} ≤ ENNReal.ofReal (δ / 3) := by
    rw [prod_snd_set]
    refine (cheb_scaled hG.memLp hG.integral_psi _ (by positivity) (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [← hI_def, div_le_iff₀ (by positivity)]
    exact small_coef hI (by linarith) (cB_sq_le hI hnr (by exact_mod_cast h4b)
      (by exact_mod_cast hsq) hbr)
      (hN₁.trans_le (by exact_mod_cast hnN₁)) hδ hε
  have hA : ((Measure.pi fun _ : Fin (aSz n) => G).prod (Measure.pi fun _ : Fin (bSz n) => G))
      {p | p.1 ∈ {w | ε / 3 ≤ (Real.sqrt (aSz n) / (I * Real.sqrt n)) *
        |(∑ i, ψ (w i)) / Real.sqrt (aSz n)|}} ≤ ENNReal.ofReal (δ / 3) := by
    rw [prod_fst_set]
    refine (cheb_scaled hG.memLp hG.integral_psi _ (by positivity) (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [← hI_def, div_le_iff₀ (by positivity)]
    exact small_coef hI (by linarith) (cA_sq_le hI (by linarith) (by exact_mod_cast hsq) har)
      (hN₂.trans_le (by exact_mod_cast haN₂)) hδ hε
  refine (measure_mono (core_incl hI hn8 h4b h2a)).trans ?_
  refine (measure_union_le _ _).trans ?_
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add hn hB)) hA).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  ring_nf
  exact le_rfl

private lemma integral_map_div {G : Measure ℝ} {s : ℝ} {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ y, f y ∂(G.map fun x => x / s) = ∫ x, f (x / s) ∂G :=
  integral_map (by fun_prop) hf.aestronglyMeasurable

private lemma hasCompactSupport_comp_div {φ : ℝ → ℝ} (hφ : HasCompactSupport φ) {s : ℝ}
    (hs : 0 < s) :
    HasCompactSupport fun x => φ (x / s) := by
  have := hφ.comp_homeomorph (Homeomorph.mulRight₀ s⁻¹ (inv_ne_zero hs.ne'))
  convert this using 1
  ext x
  simp [div_eq_mul_inv]

/-- Rescaling: if `ψ` is a location score of `G`, then `y ↦ s ψ (s y)` is one of the law of
`X / s`. -/
private lemma IsLocScore.scale {G : Measure ℝ} {ψ : ℝ → ℝ} (hG : IsLocScore G ψ) {s : ℝ}
    (hs : 0 < s) :
    IsLocScore (G.map fun x => x / s) (fun y => s * ψ (s * y)) where
  isProb := by
    have := hG.isProb
    infer_instance
  symm := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    conv_rhs => rw [← hG.symm]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext x
    simp only [Function.comp_apply]
    ring
  meas := by
    have := hG.meas
    fun_prop
  odd := fun y => by
    rw [mul_neg, hG.odd]
    ring
  memLp := by
    have hm := hG.meas
    rw [memLp_map_measure_iff
      (show Measurable fun y => s * ψ (s * y) by fun_prop).aestronglyMeasurable
      (by fun_prop)]
    have : (fun y => s * ψ (s * y)) ∘ (fun x => x / s) = fun x => s * ψ x := by
      ext x
      simp only [Function.comp_apply]
      rw [mul_div_cancel₀ x hs.ne']
    rw [this]
    exact hG.memLp.const_mul s
  ibp := fun φ hφ hφs => by
    have hm := hG.meas
    rw [integral_map_div (hφ.continuous_deriv le_rfl).measurable,
      integral_map_div (by have := hφ.continuous; fun_prop)]
    have hh : ContDiff ℝ 1 fun x => φ (x / s) := hφ.comp (contDiff_id.div_const s)
    have hd : ∀ x, deriv (fun x => φ (x / s)) x = deriv φ (x / s) * (1 / s) := fun x => by
      have : HasDerivAt (fun x => φ (x / s)) (deriv φ (x / s) * (1 / s)) x :=
        ((hφ.differentiable one_ne_zero) (x / s)).hasDerivAt.comp x
          (by simpa using (hasDerivAt_id x).div_const s)
      exact this.deriv
    have key := hG.ibp _ hh (hasCompactSupport_comp_div hφs hs)
    simp_rw [hd] at key
    rw [integral_mul_const] at key
    have e : ∀ x, φ (x / s) * (s * ψ (s * (x / s))) = s * (φ (x / s) * ψ x) := fun x => by
      rw [mul_div_cancel₀ x hs.ne']
      ring
    simp_rw [e]
    rw [integral_const_mul, ← key]
    field_simp
  pos := by
    have hm := hG.meas
    rw [integral_map_div (by fun_prop)]
    have e : ∀ x, (s * ψ (s * (x / s))) ^ 2 = s ^ 2 * ψ x ^ 2 := fun x => by
      rw [mul_div_cancel₀ x hs.ne']
      ring
    simp_rw [e]
    rw [integral_const_mul]
    exact mul_pos (by positivity) hG.pos

private lemma IsLocScore.scale_integral {G : Measure ℝ} {ψ : ℝ → ℝ} (hG : IsLocScore G ψ) {s : ℝ}
    (hs : 0 < s) :
    ∫ y, (s * ψ (s * y)) ^ 2 ∂(G.map fun x => x / s) = s ^ 2 * ∫ x, ψ x ^ 2 ∂G := by
  have hm := hG.meas
  rw [integral_map_div (by fun_prop)]
  have e : ∀ x, (s * ψ (s * (x / s))) ^ 2 = s ^ 2 * ψ x ^ 2 := fun x => by
    rw [mul_div_cancel₀ x hs.ne']
    ring
  simp_rw [e]
  rw [integral_const_mul]

private lemma continuous_of_forall_ac {g : ℝ → ℝ}
    (hAC : ∀ a b, AbsolutelyContinuousOnInterval g a b) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x
  have h := (hAC (x - 1) (x + 1)).continuousOn
  rw [Set.uIcc_of_le (by linarith)] at h
  exact h.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

private lemma map_neg_withDensity {f : ℝ → ℝ≥0∞} :
    (volume.withDensity f).map (fun x => -x) = volume.withDensity (fun x => f (-x)) := by
  ext S hS
  rw [Measure.map_apply measurable_neg hS, withDensity_apply _ (measurable_neg hS),
    withDensity_apply _ hS, ← lintegral_indicator (measurable_neg hS), ← lintegral_indicator hS,
    ← lintegral_neg_eq_self]
  congr 1
  ext x
  by_cases hx : x ∈ S <;> simp [Set.indicator, hx]

private lemma even_of_symm {g : ℝ → ℝ} (hgc : Continuous g) (hg0 : ∀ x, 0 ≤ g x) {G : Measure ℝ}
    (hsymm : G.map (fun x => -x) = G)
    (hGg : G = volume.withDensity (fun x => ENNReal.ofReal (g x))) (x : ℝ) : g (-x) = g x := by
  have hm : Measurable (fun x => ENNReal.ofReal (g x)) :=
    ENNReal.measurable_ofReal.comp hgc.measurable
  have hmn : Measurable (fun x => ENNReal.ofReal (g (-x))) :=
    ENNReal.measurable_ofReal.comp (hgc.comp continuous_neg).measurable
  have h1 : volume.withDensity (fun x => ENNReal.ofReal (g (-x))) =
      volume.withDensity (fun x => ENNReal.ofReal (g x)) := by
    rw [← map_neg_withDensity (f := fun x => ENNReal.ofReal (g x)), ← hGg, hsymm]
  rw [withDensity_eq_iff_of_sigmaFinite hmn.aemeasurable hm.aemeasurable] at h1
  have h2 : (fun x => g (-x)) =ᵐ[volume] g := h1.mono fun x hx => by
    simpa [ENNReal.ofReal_eq_ofReal_iff (hg0 _) (hg0 _)] using hx
  have h3 := (Continuous.ae_eq_iff_eq volume (hgc.comp continuous_neg) hgc).1 h2
  exact congrFun h3 x

private lemma deriv_eq_zero_of_eq_zero {g : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ g x) {x : ℝ} (hx : g x = 0) :
    deriv g x = 0 :=
  IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => by rw [hx]; exact hg0 y)

private lemma integral_withDensity_ofReal {g : ℝ → ℝ} (hgc : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (h : ℝ → ℝ) :
    ∫ x, h x ∂(volume.withDensity fun x => ENNReal.ofReal (g x)) = ∫ x, g x * h x := by
  rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable fun x => ENNReal.ofReal (g x) from
      ENNReal.measurable_ofReal.comp hgc.measurable)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  ext x
  rw [ENNReal.toReal_ofReal (hg0 x), smul_eq_mul]

private lemma integrable_withDensity_ofReal {g : ℝ → ℝ} (hgc : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    {h : ℝ → ℝ} :
    Integrable h (volume.withDensity fun x => ENNReal.ofReal (g x)) ↔
      Integrable (fun x => g x * h x) := by
  rw [integrable_withDensity_iff_integrable_smul'
    (show Measurable fun x => ENNReal.ofReal (g x) from
      ENNReal.measurable_ofReal.comp hgc.measurable)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have : (fun x => (ENNReal.ofReal (g x)).toReal • h x) = fun x => g x * h x := by
    ext x
    rw [ENNReal.toReal_ofReal (hg0 x), smul_eq_mul]
  rw [this]

/-- The location score of a density `g`: `-g'/g`. -/
private noncomputable def scoreOf (g : ℝ → ℝ) (x : ℝ) : ℝ := -(deriv g x / g x)

private lemma mul_scoreOf {g : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ g x) (x : ℝ) :
    g x * scoreOf g x = -deriv g x := by
  unfold scoreOf
  rcases eq_or_ne (g x) 0 with h | h
  · rw [h, deriv_eq_zero_of_eq_zero hg0 h]
    simp
  · field_simp

private lemma mul_scoreOf_sq (g : ℝ → ℝ) (x : ℝ) : g x * scoreOf g x ^ 2 = deriv g x ^ 2 / g x := by
  unfold scoreOf
  rcases eq_or_ne (g x) 0 with h | h
  · simp [h]
  · field_simp

private lemma ibp_of_ac {g : ℝ → ℝ} (hAC : ∀ a b, AbsolutelyContinuousOnInterval g a b) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) :
    ∫ x, g x * deriv φ x = -∫ x, φ x * deriv g x := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hφs.isCompact.isBounded
  obtain ⟨L, hL⟩ : ∃ L : ℝ, 0 < L ∧ r < L := ⟨|r| + 1, by positivity, by
    linarith [le_abs_self r]⟩
  have hout : ∀ x, x ∉ Set.Ioc (-L) L → x ∉ tsupport φ := by
    intro x hx hmem
    have := hr hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    apply hx
    rw [Set.mem_Ioc]
    constructor <;> cases abs_cases x <;> linarith
  have hφAC : AbsolutelyContinuousOnInterval φ (-L) L :=
    ContDiffOn.absolutelyContinuousOnInterval hφ.contDiffOn
  have key := hφAC.integral_mul_deriv_eq_deriv_mul (hAC (-L) L)
  have hφL : φ L = 0 := image_eq_zero_of_notMem_tsupport fun hmem => by
    have := hr hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hL.1] at this
    linarith
  have hφmL : φ (-L) = 0 := image_eq_zero_of_notMem_tsupport fun hmem => by
    have := hr hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hL.1] at this
    linarith
  rw [hφL, hφmL, zero_mul, zero_mul, sub_zero, zero_sub] at key
  have hle : -L ≤ L := by linarith
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle] at key
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (hout x hx), zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have : deriv φ x = 0 := by
        by_contra hne
        exact hout x hx (support_deriv_subset hne)
      rw [this, zero_mul])] at key
  rw [key, neg_neg]
  congr 1
  ext x
  ring

private lemma fisher_pos {g : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ g x) {G : Measure ℝ} [IsProbabilityMeasure G]
    (hGg : G = volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (hAC : ∀ a b, AbsolutelyContinuousOnInterval g a b)
    (hFI : Integrable (fun x => deriv g x ^ 2 / g x)) : 0 < ∫ x, deriv g x ^ 2 / g x := by
  have hnn : 0 ≤ fun x => deriv g x ^ 2 / g x := fun x => div_nonneg (sq_nonneg _) (hg0 x)
  rcases (integral_nonneg hnn).lt_or_eq with h | h
  · exact h
  exfalso
  have hae := (integral_eq_zero_iff_of_nonneg hnn hFI).1 h.symm
  have hd : ∀ᵐ x ∂volume, deriv g x = 0 := hae.mono fun x hx => by
    simp only [Pi.zero_apply] at hx
    rcases eq_or_ne (g x) 0 with hg | hg
    · exact deriv_eq_zero_of_eq_zero hg0 hg
    · rw [div_eq_zero_iff] at hx
      rcases hx with hx | hx
      · exact pow_eq_zero_iff (two_ne_zero) |>.1 hx
      · exact absurd hx hg
  have hconst : ∀ b, g b = g 0 := by
    intro b
    have h1 := (hAC 0 b).integral_deriv_eq_sub
    have h2 : ∫ x in (0 : ℝ)..b, deriv g x = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
        (hd.mono fun x hx _ => hx)]
      simp
    linarith
  have hG : G = ENNReal.ofReal (g 0) • volume := by
    rw [hGg]
    have : (fun x => ENNReal.ofReal (g x)) = fun _ => ENNReal.ofReal (g 0) := by
      ext x
      rw [hconst x]
    rw [this, withDensity_const]
  have huniv := measure_univ (μ := G)
  rw [hG, FunLike.coe_smul, Pi.smul_apply, Real.volume_univ, smul_eq_mul] at huniv
  rcases eq_or_ne (ENNReal.ofReal (g 0)) 0 with h0 | h0
  · rw [h0, zero_mul] at huniv
    exact zero_ne_one huniv
  · rw [ENNReal.mul_top h0] at huniv
    exact ENNReal.top_ne_one huniv

/-- The hypotheses of the theorem make `-g'/g` a location score of `G`. -/
private lemma isLocScore_of_density {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ}
    (hsymm : G.map (fun x => -x) = G) (hg0 : ∀ x, 0 ≤ g x)
    (hGg : G = volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (hAC : ∀ a b, AbsolutelyContinuousOnInterval g a b)
    (hFI : Integrable (fun x => deriv g x ^ 2 / g x)) :
    IsLocScore G (scoreOf g) ∧ ∫ x, scoreOf g x ^ 2 ∂G = ∫ x, deriv g x ^ 2 / g x := by
  have hgc := continuous_of_forall_ac hAC
  have hmeas : Measurable (scoreOf g) := by
    unfold scoreOf
    exact ((measurable_deriv g).div hgc.measurable).neg
  have hI : ∫ x, scoreOf g x ^ 2 ∂G = ∫ x, deriv g x ^ 2 / g x := by
    rw [hGg, integral_withDensity_ofReal hgc hg0]
    simp_rw [mul_scoreOf_sq]
  refine ⟨⟨inferInstance, hsymm, hmeas, fun x => ?_, ?_, fun φ hφ hφs => ?_, ?_⟩, hI⟩
  · have hev := even_of_symm hgc hg0 hsymm hGg
    have hgfun : (fun y => g (-y)) = g := funext hev
    have hd : deriv g (-x) = -deriv g x := by
      have := deriv_comp_neg g x
      rw [hgfun] at this
      linarith
    unfold scoreOf
    rw [hd, hev x]
    ring
  · rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable, hGg,
      integrable_withDensity_ofReal hgc hg0]
    simp_rw [mul_scoreOf_sq]
    exact hFI
  · rw [hGg, integral_withDensity_ofReal hgc hg0, integral_withDensity_ofReal hgc hg0,
      ibp_of_ac hAC hφ hφs]
    have : ∀ x, g x * (φ x * scoreOf g x) = -(φ x * deriv g x) := fun x => by
      rw [mul_left_comm, mul_scoreOf hg0, mul_neg]
    simp_rw [this]
    rw [integral_neg]
  · rw [hI]
    exact fisher_pos hg0 hGg hAC hFI

private lemma measure_singleton_of_density {G : Measure ℝ} {g : ℝ → ℝ}
    (hGg : G = volume.withDensity (fun x => ENNReal.ofReal (g x))) (v : ℝ) : G {v} = 0 := by
  rw [hGg]
  exact withDensity_absolutelyContinuous _ _ (Real.volume_singleton)

/-- The estimator on a sample split into a scale pair `y`, a selection block `w'` and a
correction block `w`: the one-step estimator of `w / s` with the score selected on `w' / s`,
rescaled by `s = |y 0 - y 1|`. -/
private noncomputable def estMain (n : ℕ) (y : Fin 2 → ℝ) (w' : Fin (aSz n) → ℝ)
    (w : Fin (bSz n) → ℝ) : ℝ :=
  if y 0 = y 1 then y 0 else
    |y 0 - y 1| * oneStep (fam (sel (kSz n) fun i => w' i / |y 0 - y 1|))
      fun j => w j / |y 0 - y 1|

/-- The adaptive estimator of the centre of symmetry. -/
private noncomputable def est (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  if h : 3 + aSz n ≤ n then
    estMain n (fun i => x ⟨i, by have := i.isLt; omega⟩)
      (fun i => x ⟨2 + i, by have := i.isLt; omega⟩)
      (fun j => x ⟨2 + (aSz n + j), by have := j.isLt; unfold bSz at this; omega⟩)
  else (∑ i, x i) / n

private lemma estMain_add (n : ℕ) (hb : 0 < bSz n) (y : Fin 2 → ℝ) (w' : Fin (aSz n) → ℝ)
    (w : Fin (bSz n) → ℝ) (c : ℝ) :
    estMain n (fun i => y i + c) (fun i => w' i + c) (fun j => w j + c) =
      estMain n y w' w + c := by
  unfold estMain
  by_cases h : y 0 = y 1
  · simp [h]
  · have h' : ¬ y 0 + c = y 1 + c := fun h'' => h (add_right_cancel h'')
    rw [ite_eq_right h', ite_eq_right h]
    have hs : 0 < |y 0 - y 1| := abs_pos.2 (sub_ne_zero.2 h)
    have e2 : |y 0 + c - (y 1 + c)| = |y 0 - y 1| := by ring_nf
    rw [e2]
    have e3 : (fun i => (w' i + c) / |y 0 - y 1|) =
        fun i => w' i / |y 0 - y 1| + c / |y 0 - y 1| := by
      ext i
      ring
    have e4 : (fun j => (w j + c) / |y 0 - y 1|) =
        fun j => w j / |y 0 - y 1| + c / |y 0 - y 1| := by
      ext j
      ring
    rw [e3, e4, sel_add (one_le_aSz n), oneStep_add hb]
    field_simp

private lemma estMain_mul (n : ℕ) (y : Fin 2 → ℝ) (w' : Fin (aSz n) → ℝ) (w : Fin (bSz n) → ℝ)
    {a : ℝ} (ha : 0 < a) :
    estMain n (fun i => a * y i) (fun i => a * w' i) (fun j => a * w j) =
      a * estMain n y w' w := by
  unfold estMain
  by_cases h : y 0 = y 1
  · simp [h]
  · have h' : ¬ a * y 0 = a * y 1 := fun h'' => h (mul_left_cancel₀ ha.ne' h'')
    rw [ite_eq_right h', ite_eq_right h]
    have e2 : |a * y 0 - a * y 1| = a * |y 0 - y 1| := by
      rw [← mul_sub, abs_mul, abs_of_pos ha]
    rw [e2]
    have e3 : (fun i => a * w' i / (a * |y 0 - y 1|)) = fun i => w' i / |y 0 - y 1| := by
      ext i
      rw [mul_div_mul_left _ _ ha.ne']
    have e4 : (fun j => a * w j / (a * |y 0 - y 1|)) = fun j => w j / |y 0 - y 1| := by
      ext j
      rw [mul_div_mul_left _ _ ha.ne']
    rw [e3, e4]
    ring

private lemma est_add (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (c : ℝ) :
    est n (fun i => x i + c) = est n x + c := by
  unfold est
  split_ifs with h
  · exact estMain_add n (by unfold bSz; omega) _ _ _ c
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp

private lemma est_mul (n : ℕ) (x : Fin n → ℝ) {a : ℝ} (ha : 0 < a) :
    est n (fun i => a * x i) = a * est n x := by
  unfold est
  split_ifs with h
  · exact estMain_mul n _ _ _ ha
  · rw [← Finset.mul_sum, mul_div_assoc]

private lemma measurable_estMain (n : ℕ) :
    Measurable fun q : (Fin 2 → ℝ) × ((Fin (aSz n) → ℝ) × (Fin (bSz n) → ℝ)) =>
      estMain n q.1 q.2.1 q.2.2 := by
  have hy0 : Measurable fun q : (Fin 2 → ℝ) × ((Fin (aSz n) → ℝ) × (Fin (bSz n) → ℝ)) =>
      q.1 0 := (measurable_pi_apply 0).comp measurable_fst
  have hy1 : Measurable fun q : (Fin 2 → ℝ) × ((Fin (aSz n) → ℝ) × (Fin (bSz n) → ℝ)) =>
      q.1 1 := (measurable_pi_apply 1).comp measurable_fst
  have hs : Measurable fun q : (Fin 2 → ℝ) × ((Fin (aSz n) → ℝ) × (Fin (bSz n) → ℝ)) =>
      |q.1 0 - q.1 1| := (hy0.sub hy1).abs
  have hz' : Measurable fun q : (Fin 2 → ℝ) × ((Fin (aSz n) → ℝ) × (Fin (bSz n) → ℝ)) =>
      fun i => q.2.1 i / |q.1 0 - q.1 1| :=
    Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).div hs
  have hz : Measurable fun q : (Fin 2 → ℝ) × ((Fin (aSz n) → ℝ) × (Fin (bSz n) → ℝ)) =>
      fun j => q.2.2 j / |q.1 0 - q.1 1| :=
    Measurable.of_eval fun j =>
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)).div hs
  have hmk : ∀ k, Measurable (oneStep (fam k) : (Fin (bSz n) → ℝ) → ℝ) := fun k =>
    measurable_oneStep (bnd_fam k).continuous.measurable
  have h1 : Measurable fun r : ℕ × (Fin (bSz n) → ℝ) => oneStep (fam r.1) r.2 :=
    measurable_from_prod_countable_right fun k => hmk k
  have h2 := h1.comp (((measurable_sel (kSz n)).comp hz').prodMk hz)
  unfold estMain
  exact Measurable.ite (measurableSet_eq_fun hy0 hy1) hy0 (hs.mul h2)

/-- The block decomposition of a sample of size `n ≥ 3 + aSz n`. -/
private def splitBlocks (n : ℕ) (h : 3 + aSz n ≤ n) (x : Fin n → ℝ) :
    (Fin 2 → ℝ) × ((Fin (aSz n) → ℝ) × (Fin (bSz n) → ℝ)) :=
  ((fun i => x ⟨i, by have := i.isLt; omega⟩),
    ((fun i => x ⟨2 + i, by have := i.isLt; omega⟩),
      (fun j => x ⟨2 + (aSz n + j), by have := j.isLt; unfold bSz at this; omega⟩)))

private lemma est_eq_estMain (n : ℕ) (h : 3 + aSz n ≤ n) (x : Fin n → ℝ) :
    est n x = estMain n (splitBlocks n h x).1 (splitBlocks n h x).2.1 (splitBlocks n h x).2.2 := by
  unfold est
  rw [dite_eq_left h]
  rfl

private lemma measurePreserving_splitBlocks (G : Measure ℝ) [IsProbabilityMeasure G] (n : ℕ)
    (h : 3 + aSz n ≤ n) :
    MeasurePreserving (splitBlocks n h) (Measure.pi fun _ => G)
      ((Measure.pi fun _ : Fin 2 => G).prod
        ((Measure.pi fun _ : Fin (aSz n) => G).prod (Measure.pi fun _ : Fin (bSz n) => G))) := by
  have hab : 2 + (aSz n + bSz n) = n := by unfold bSz; omega
  have h1 := measurePreserving_split G hab
  have h2 := measurePreserving_split G (a := aSz n) (b := bSz n) rfl
  exact ((MeasurePreserving.id _).prod h2).comp h1

private lemma sum_splitBlocks (n : ℕ) (h : 3 + aSz n ≤ n) (f : ℝ → ℝ) (x : Fin n → ℝ) :
    ∑ i, f (x i) = ∑ i, f ((splitBlocks n h x).1 i) +
      (∑ i, f ((splitBlocks n h x).2.1 i) + ∑ j, f ((splitBlocks n h x).2.2 j)) := by
  have hab : 2 + (aSz n + bSz n) = n := by unfold bSz; omega
  rw [sum_split hab (fun i => f (x i)),
    sum_split (a := aSz n) (b := bSz n) rfl (fun j => f (x ⟨2 + j, by omega⟩))]
  rfl

private lemma measurePreserving_div_blocks (G : Measure ℝ) [IsProbabilityMeasure G] (a b : ℕ)
    (s : ℝ) :
    MeasurePreserving (fun p : (Fin a → ℝ) × (Fin b → ℝ) =>
        ((fun i => p.1 i / s), (fun j => p.2 j / s)))
      ((Measure.pi fun _ : Fin a => G).prod (Measure.pi fun _ : Fin b => G))
      ((Measure.pi fun _ : Fin a => G.map fun x => x / s).prod
        (Measure.pi fun _ : Fin b => G.map fun x => x / s)) := by
  refine ⟨by fun_prop, ?_⟩
  rw [← pi_map_div G a s, ← pi_map_div G b s, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  rfl

/-- For a fixed scale pair `y` with `y 0 ≠ y 1`, the conditional error probability tends to `0`:
this is the core lemma for the rescaled law `G.map (· / |y 0 - y 1|)`. -/
private lemma slice_tendsto {G : Measure ℝ} {ψ : ℝ → ℝ} (hG : IsLocScore G ψ) {ε : ℝ} (hε : 0 < ε)
    (y : Fin 2 → ℝ) (hy : y 0 ≠ y 1) :
    Tendsto (fun n => ((Measure.pi fun _ : Fin (aSz n) => G).prod
        (Measure.pi fun _ : Fin (bSz n) => G))
      {p | ε ≤ |Real.sqrt n * estMain n y p.1 p.2 -
        (∑ i, ψ (y i) + (∑ i, ψ (p.1 i) + ∑ j, ψ (p.2 j))) / ((∫ x, ψ x ^ 2 ∂G) * Real.sqrt n)|})
      atTop (𝓝 0) := by
  have := hG.isProb
  obtain ⟨I, hI_def⟩ : ∃ I, I = ∫ x, ψ x ^ 2 ∂G := ⟨_, rfl⟩
  have hI : 0 < I := hI_def ▸ hG.pos
  rw [← hI_def]
  obtain ⟨s, hs_def⟩ : ∃ s, s = |y 0 - y 1| := ⟨_, rfl⟩
  have hs : 0 < s := hs_def ▸ abs_pos.2 (sub_ne_zero.2 hy)
  have hGs := hG.scale hs
  have hIs := hG.scale_integral hs
  rw [← hI_def] at hIs
  have := hGs.isProb
  -- the deterministic term
  have hdet : Tendsto (fun n : ℕ => |ψ (y 0) + ψ (y 1)| / (I * Real.sqrt n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have h2 := (h1.const_mul_atTop hI).inv_tendsto_atTop
    simpa [div_eq_mul_inv] using h2.const_mul |ψ (y 0) + ψ (y 1)|
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  rcases eq_or_ne δ ⊤ with rfl | hδt
  · exact Eventually.of_forall fun _ => le_top
  have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδt
  filter_upwards [core_lemma hGs (show 0 < ε / (2 * s) by positivity) hδr,
    hdet.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))] with n hn hd
  rw [hIs] at hn
  refine le_trans ?_ (hn.trans (le_of_eq (ENNReal.ofReal_toReal hδt)))
  refine (measure_mono ?_).trans
    (Measure.le_map_apply (measurePreserving_div_blocks G (aSz n) (bSz n) s).measurable.aemeasurable
      _) |>.trans (le_of_eq (by rw [(measurePreserving_div_blocks G (aSz n) (bSz n) s).map_eq]))
  intro p hp
  simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hp ⊢
  have hsy : |y 0 - y 1| = s := hs_def.symm
  unfold estMain at hp
  rw [ite_eq_right hy, hsy, Fin.sum_univ_two] at hp
  have hsn : 0 < Real.sqrt n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp at hp
      linarith [abs_nonneg (0 : ℝ)]
    · exact Real.sqrt_pos.2 (by exact_mod_cast hpos)
  have e1 : ∀ i, s * ψ (s * (p.1 i / s)) = s * ψ (p.1 i) := fun i => by
    rw [mul_div_cancel₀ _ hs.ne']
  have e2 : ∀ j, s * ψ (s * (p.2 j / s)) = s * ψ (p.2 j) := fun j => by
    rw [mul_div_cancel₀ _ hs.ne']
  simp_rw [e1, e2]
  obtain ⟨X, hX⟩ : ∃ X, X = Real.sqrt n * oneStep (fam (sel (kSz n) fun i => p.1 i / s))
      (fun j => p.2 j / s) - (∑ i, s * ψ (p.1 i) + ∑ j, s * ψ (p.2 j)) /
        (s ^ 2 * I * Real.sqrt n) := ⟨_, rfl⟩
  rw [← hX]
  have hkey : Real.sqrt n * (s * oneStep (fam (sel (kSz n) fun i => p.1 i / s))
        (fun j => p.2 j / s)) -
      (ψ (y 0) + ψ (y 1) + (∑ i, ψ (p.1 i) + ∑ j, ψ (p.2 j))) / (I * Real.sqrt n) =
      s * X - (ψ (y 0) + ψ (y 1)) / (I * Real.sqrt n) := by
    rw [hX, ← Finset.mul_sum, ← Finset.mul_sum]
    field_simp
    ring
  rw [hkey] at hp
  have h3 : |(ψ (y 0) + ψ (y 1)) / (I * Real.sqrt n)| < ε / 2 := by
    rw [abs_div, abs_of_pos (mul_pos hI hsn)]
    exact hd
  have h4 : ε / 2 ≤ s * |X| := by
    have := abs_sub (s * X) ((ψ (y 0) + ψ (y 1)) / (I * Real.sqrt n))
    rw [abs_mul, abs_of_pos hs] at this
    linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma pi_two_diag_null {G : Measure ℝ} [IsProbabilityMeasure G] (hatom : ∀ v, G {v} = 0) :
    (Measure.pi fun _ : Fin 2 => G) {y | y 0 = y 1} = 0 := by
  have h := measurePreserving_finTwoArrow G
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have : {y : Fin 2 → ℝ | y 0 = y 1} = MeasurableEquiv.finTwoArrow ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by
    ext y
    simp [MeasurableEquiv.finTwoArrow]
  rw [this, h.measure_preimage hS.nullMeasurableSet, Measure.prod_apply hS]
  simp [hatom]

private lemma measurableSet_errEvent {ψ : ℝ → ℝ} (hψm : Measurable ψ) (n : ℕ) (ε I : ℝ) :
    MeasurableSet {q : (Fin 2 → ℝ) × ((Fin (aSz n) → ℝ) × (Fin (bSz n) → ℝ)) |
      ε ≤ |Real.sqrt n * estMain n q.1 q.2.1 q.2.2 -
        (∑ i, ψ (q.1 i) + (∑ i, ψ (q.2.1 i) + ∑ j, ψ (q.2.2 j))) / (I * Real.sqrt n)|} := by
  have h1 : Measurable fun q : (Fin 2 → ℝ) × ((Fin (aSz n) → ℝ) × (Fin (bSz n) → ℝ)) =>
      ∑ i, ψ (q.1 i) :=
    Finset.measurable_sum _ fun i _ => hψm.comp ((measurable_pi_apply i).comp measurable_fst)
  have h2 : Measurable fun q : (Fin 2 → ℝ) × ((Fin (aSz n) → ℝ) × (Fin (bSz n) → ℝ)) =>
      ∑ i, ψ (q.2.1 i) :=
    Finset.measurable_sum _ fun i _ =>
      hψm.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
  have h3 : Measurable fun q : (Fin 2 → ℝ) × ((Fin (aSz n) → ℝ) × (Fin (bSz n) → ℝ)) =>
      ∑ j, ψ (q.2.2 j) :=
    Finset.measurable_sum _ fun j _ =>
      hψm.comp ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))
  have h4 : Measurable fun q : (Fin 2 → ℝ) × ((Fin (aSz n) → ℝ) × (Fin (bSz n) → ℝ)) =>
      Real.sqrt n * estMain n q.1 q.2.1 q.2.2 -
        (∑ i, ψ (q.1 i) + (∑ i, ψ (q.2.1 i) + ∑ j, ψ (q.2.2 j))) / (I * Real.sqrt n) :=
    ((measurable_estMain n).const_mul _).sub ((h1.add (h2.add h3)).div_const _)
  exact measurableSet_le measurable_const h4.abs

/-- **Consistency of the estimator**: `√n T_n` is asymptotically equivalent to the efficient
linear statistic, in probability. -/
private lemma est_consistent {G : Measure ℝ} {ψ : ℝ → ℝ} (hG : IsLocScore G ψ)
    (hatom : ∀ v, G {v} = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => G) {x | ε ≤ |Real.sqrt n * est n x -
      (∑ i, ψ (x i)) / ((∫ x, ψ x ^ 2 ∂G) * Real.sqrt n)|}) atTop (𝓝 0) := by
  have := hG.isProb
  obtain ⟨I, hI_def⟩ : ∃ I, I = ∫ x, ψ x ^ 2 ∂G := ⟨_, rfl⟩
  rw [← hI_def]
  have hψm := hG.meas
  have hEm : ∀ n, MeasurableSet {q : (Fin 2 → ℝ) × ((Fin (aSz n) → ℝ) × (Fin (bSz n) → ℝ)) |
      ε ≤ |Real.sqrt n * estMain n q.1 q.2.1 q.2.2 -
        (∑ i, ψ (q.1 i) + (∑ i, ψ (q.2.1 i) + ∑ j, ψ (q.2.2 j))) / (I * Real.sqrt n)|} :=
    fun n => measurableSet_errEvent hψm n ε I
  set F : ℕ → (Fin 2 → ℝ) → ℝ≥0∞ := fun n y =>
    ((Measure.pi fun _ : Fin (aSz n) => G).prod (Measure.pi fun _ : Fin (bSz n) => G))
      (Prod.mk y ⁻¹' {q : (Fin 2 → ℝ) × ((Fin (aSz n) → ℝ) × (Fin (bSz n) → ℝ)) |
        ε ≤ |Real.sqrt n * estMain n q.1 q.2.1 q.2.2 -
          (∑ i, ψ (q.1 i) + (∑ i, ψ (q.2.1 i) + ∑ j, ψ (q.2.2 j))) / (I * Real.sqrt n)|})
    with hF
  have hlim : Tendsto (fun n => ∫⁻ y, F n y ∂(Measure.pi fun _ : Fin 2 => G)) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := Measure.pi fun _ : Fin 2 => G)
      (F := F) (f := fun _ => 0) (fun _ => 1) (fun n => measurable_measure_prodMk_left (hEm n))
      (fun n => ae_of_all _ fun y => prob_le_one) (by simp) ?_
    · simpa using this
    · have hnull := pi_two_diag_null hatom
      have hae : ∀ᵐ y ∂(Measure.pi fun _ : Fin 2 => G), y 0 ≠ y 1 := by
        rw [ae_iff]
        simpa using hnull
      filter_upwards [hae] with y hy
      have h := slice_tendsto hG hε y hy
      rw [← hI_def] at h
      simpa only [hF, Set.preimage_ofPred_eq] using h
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 8] with n hn8
  have h := two_aSz_le hn8
  have h3 : 3 + aSz n ≤ n := by have := one_le_aSz n; omega
  have hmp := measurePreserving_splitBlocks G n h3
  have hset : {x : Fin n → ℝ | ε ≤ |Real.sqrt n * est n x -
      (∑ i, ψ (x i)) / (I * Real.sqrt n)|} = splitBlocks n h3 ⁻¹'
      {q | ε ≤ |Real.sqrt n * estMain n q.1 q.2.1 q.2.2 -
        (∑ i, ψ (q.1 i) + (∑ i, ψ (q.2.1 i) + ∑ j, ψ (q.2.2 j))) / (I * Real.sqrt n)|} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [est_eq_estMain n h3 x, sum_splitBlocks n h3 ψ x]
  rw [hset, hmp.measure_preimage (hEm n).nullMeasurableSet, Measure.prod_apply (hEm n)]

private lemma integral_eval_infinitePi {G : Measure ℝ} [IsProbabilityMeasure G] (k : ℕ) {F : ℝ → ℝ}
    (hF : Measurable F) :
    ∫ ω, F (ω k) ∂(Measure.infinitePi fun _ : ℕ => G) = ∫ x, F x ∂G := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => G) k).map_eq
  rw [← integral_map (measurable_pi_apply k).aemeasurable
    (by rw [h]; exact hF.aestronglyMeasurable),
    h]

/-- The central limit theorem for the efficient score on the infinite product space. -/
private lemma clt_score {G : Measure ℝ} [IsProbabilityMeasure G] {ψ : ℝ → ℝ} (hG : IsLocScore G ψ) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℝ) => (Real.sqrt n)⁻¹ *
        ∑ k ∈ Finset.range n, (∫ x, ψ x ^ 2 ∂G)⁻¹ * ψ (ω k)) atTop id
      (fun _ => Measure.infinitePi fun _ : ℕ => G)
      (gaussianReal 0 (∫ x, ψ x ^ 2 ∂G)⁻¹.toNNReal) := by
  obtain ⟨I, hI_def⟩ : ∃ I, I = ∫ x, ψ x ^ 2 ∂G := ⟨_, rfl⟩
  have hI : 0 < I := hI_def ▸ hG.pos
  rw [← hI_def]
  have hψm := hG.meas
  have hc : Measurable fun x => I⁻¹ * ψ x := hψm.const_mul _
  have hindep : iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) => I⁻¹ * ψ (ω k))
      (Measure.infinitePi fun _ : ℕ => G) :=
    iIndepFun_infinitePi (X := fun _ x => I⁻¹ * ψ x) fun _ => hc
  have hlaw : ∀ k, (Measure.infinitePi fun _ : ℕ => G).map (fun ω : ℕ → ℝ => I⁻¹ * ψ (ω k)) =
      G.map fun x => I⁻¹ * ψ x := by
    intro k
    have : (fun ω : ℕ → ℝ => I⁻¹ * ψ (ω k)) = (fun x => I⁻¹ * ψ x) ∘ fun ω => ω k := rfl
    rw [this, ← Measure.map_map hc (measurable_pi_apply k), Measure.infinitePi_map_eval]
  have hident : ∀ k, IdentDistrib (fun ω : ℕ → ℝ => I⁻¹ * ψ (ω k))
      (fun ω : ℕ → ℝ => I⁻¹ * ψ (ω 0)) (Measure.infinitePi fun _ : ℕ => G)
      (Measure.infinitePi fun _ : ℕ => G) := fun k =>
    ⟨(hc.comp (measurable_pi_apply k)).aemeasurable, (hc.comp (measurable_pi_apply 0)).aemeasurable,
      by rw [hlaw, hlaw]⟩
  have hmem : MemLp (fun ω : ℕ → ℝ => I⁻¹ * ψ (ω 0)) 2 (Measure.infinitePi fun _ : ℕ => G) :=
    (hG.memLp.const_mul I⁻¹).comp_measurePreserving (measurePreserving_eval_infinitePi _ 0)
  have hmean : ∫ ω, I⁻¹ * ψ (ω 0) ∂(Measure.infinitePi fun _ : ℕ => G) = 0 := by
    rw [integral_eval_infinitePi 0 hc, integral_const_mul, hG.integral_psi, mul_zero]
  have hvar : Var[fun ω : ℕ → ℝ => I⁻¹ * ψ (ω 0); Measure.infinitePi fun _ : ℕ => G] = I⁻¹ := by
    rw [variance_of_integral_eq_zero (X := fun ω : ℕ → ℝ => I⁻¹ * ψ (ω 0))
      (hc.comp (measurable_pi_apply 0)).aemeasurable hmean,
      integral_eval_infinitePi 0 (hc.pow_const 2)]
    simp_rw [mul_pow]
    rw [integral_const_mul, ← hI_def]
    field_simp
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (P' := gaussianReal 0 I⁻¹.toNNReal) (Y := id)
    (X := fun (k : ℕ) (ω : ℕ → ℝ) => I⁻¹ * ψ (ω k)) (by rw [hvar]; exact HasLaw.id)
    hmem hindep hident
  simp only [hmean, mul_zero, sub_zero] at hclt
  exact hclt

/-- The central limit step: an estimator asymptotically equivalent, in probability, to the
efficient linear statistic has the efficient Gaussian limit. -/
private lemma tendsto_integral_of_consistent {G : Measure ℝ} [IsProbabilityMeasure G] {ψ : ℝ → ℝ}
    (hG : IsLocScore G ψ)
    {T : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hT : ∀ n, Measurable (T n))
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => G)
      {x | ε ≤ |Real.sqrt n * T n x - (∑ i, ψ (x i)) / ((∫ x, ψ x ^ 2 ∂G) * Real.sqrt n)|})
      atTop (𝓝 0)) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ x, f (Real.sqrt n * T n x) ∂(Measure.pi fun _ : Fin n => G))
      atTop (𝓝 (∫ x, f x ∂(gaussianReal 0 (∫ x, ψ x ^ 2 ∂G)⁻¹.toNNReal))) := by
  have hclt := clt_score hG
  obtain ⟨I, hI_def⟩ : ∃ I, I = ∫ x, ψ x ^ 2 ∂G := ⟨_, rfl⟩
  have hI : 0 < I := hI_def ▸ hG.pos
  rw [← hI_def] at hcons hclt ⊢
  have hψm := hG.meas
  have hpre : ∀ n, (Measure.infinitePi fun _ : ℕ => G).map (fun ω (i : Fin n) => ω i) =
      Measure.pi fun _ : Fin n => G := by
    intro n
    rw [Measure.map_infinitePi_infinitePi_of_inj (f := (Fin.val : Fin n → ℕ)) Fin.val_injective,
      Measure.infinitePi_eq_pi]
  have hpm : ∀ n : ℕ, Measurable fun (ω : ℕ → ℝ) (i : Fin n) => ω i := fun n =>
    Measurable.of_eval fun i => measurable_pi_apply _
  have hW : ∀ n : ℕ, AEMeasurable (fun ω : ℕ → ℝ => Real.sqrt n * T n fun i : Fin n => ω i)
      (Measure.infinitePi fun _ : ℕ => G) :=
    fun n => (((hT n).comp (hpm n)).const_mul _).aemeasurable
  have hdiff : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => G)
      ((fun (n : ℕ) (ω : ℕ → ℝ) => Real.sqrt n * T n fun i : Fin n => ω i) -
        fun (n : ℕ) (ω : ℕ → ℝ) => (Real.sqrt n)⁻¹ *
          ∑ k ∈ Finset.range n, I⁻¹ * ψ (ω k)) atTop 0 := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    refine (hcons ε hε).congr' (Eventually.of_forall fun n => ?_)
    have hmeas : MeasurableSet {x : Fin n → ℝ | ε ≤ |Real.sqrt n * T n x -
        (∑ i, ψ (x i)) / (I * Real.sqrt n)|} :=
      measurableSet_le measurable_const ((((hT n).const_mul _).sub
        ((Finset.measurable_sum _ fun i _ => hψm.comp (measurable_pi_apply i)).div_const _)).abs)
    rw [← hpre n, Measure.map_apply (hpm n) hmeas]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Pi.sub_apply, Pi.zero_apply, Real.dist_eq,
      sub_zero]
    rw [← Fin.sum_univ_eq_sum_range (fun k => I⁻¹ * ψ (ω k)) n, ← Finset.mul_sum]
    have : (Real.sqrt n)⁻¹ * (I⁻¹ * ∑ i : Fin n, ψ (ω i)) = (∑ i : Fin n, ψ (ω i)) /
        (I * Real.sqrt n) := by
      field_simp
    rw [this]
  have hconv := tendstoInDistribution_of_tendstoInMeasure_sub
    (fun (n : ℕ) (ω : ℕ → ℝ) => Real.sqrt n * T n fun i : Fin n => ω i) id hclt hdiff hW
  have := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hW
    measurable_id.aemeasurable).1 hconv f
  refine this.congr' (Eventually.of_forall fun n => ?_)
  have hfm : AEStronglyMeasurable (fun x : Fin n → ℝ => f (Real.sqrt n * T n x))
      ((Measure.infinitePi fun _ : ℕ => G).map fun ω (i : Fin n) => ω i) := by
    rw [hpre n]
    exact (f.continuous.measurable.comp ((hT n).const_mul _)).aestronglyMeasurable
  change _ = ∫ x, f (Real.sqrt n * T n x) ∂(Measure.pi fun _ : Fin n => G)
  rw [← hpre n, integral_map (hpm n).aemeasurable hfm]

private lemma measurable_est (n : ℕ) : Measurable (est n) := by
  by_cases h : 3 + aSz n ≤ n
  · have hsb : Measurable (splitBlocks n h) := by
      unfold splitBlocks
      fun_prop
    have : est n = fun x => estMain n (splitBlocks n h x).1 (splitBlocks n h x).2.1
        (splitBlocks n h x).2.2 := funext (est_eq_estMain n h)
    rw [this]
    exact (measurable_estMain n).comp hsb
  · have : est n = fun x : Fin n → ℝ => (∑ i, x i) / n := by
      funext x
      unfold est
      rw [dite_eq_right h]
    rw [this]
    fun_prop

/-- **Adaptive estimation of a centre of symmetry** (P. J. Bickel, "On adaptive estimation",
*Ann. Statist.* 10 (1982), Theorem 2.2 in Example 1, results of R. Beran (1974) and C. J. Stone
(1975)). There are measurable, translation and scale equivariant estimators `T n` of a location
parameter such that, for every law `G` on `ℝ` that is symmetric about `0` and has an absolutely
continuous density `g` with finite Fisher information `I(G) = ∫ g'² / g`, the law of
`√n T_n(X₁, …, X_n)` for i.i.d. `X_i ∼ G` converges weakly to `N(0, I(G)⁻¹)`. By equivariance
the same holds at every location `θ`; `I(G)⁻¹` is the Cramér–Rao and Hájek bound of the
parametric model in which `G` is known, so the estimators are adaptive. Estimators act on
samples of size `n ≥ 1`: the equivariance clauses are required for `0 < n` only (for `n = 0` the
translation clause would force `T 0 x = T 0 x + c`). -/
public theorem exists_adaptive_location_estimator :
    ∃ T : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ n, Measurable (T n)) ∧
      (∀ n, 0 < n → ∀ (x : Fin n → ℝ) (c : ℝ), T n (fun i => x i + c) = T n x + c) ∧
      (∀ n, 0 < n → ∀ (x : Fin n → ℝ) (a : ℝ), 0 < a → T n (fun i => a * x i) = a * T n x) ∧
      ∀ (G : ProbabilityMeasure ℝ) (g : ℝ → ℝ),
        (G : Measure ℝ).map (fun x => -x) = G →
        (∀ x, 0 ≤ g x) → (G : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (g x)) →
        (∀ a b, AbsolutelyContinuousOnInterval g a b) →
        Integrable (fun x => deriv g x ^ 2 / g x) →
        ∀ f : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ =>
          ∫ x, f (Real.sqrt n * T n x) ∂(Measure.pi fun _ : Fin n => (G : Measure ℝ)))
          atTop (𝓝 (∫ x, f x ∂(gaussianReal 0 (∫ x, deriv g x ^ 2 / g x)⁻¹.toNNReal))) := by
  refine ⟨est, measurable_est, fun n hn x c => est_add n hn x c,
    fun n _ x a ha => est_mul n x ha, ?_⟩
  intro G g hsymm hg0 hGg hAC hFI f
  obtain ⟨hLS, hI⟩ := isLocScore_of_density hsymm hg0 hGg hAC hFI
  rw [← hI]
  exact tendsto_integral_of_consistent hLS measurable_est
    (fun ε hε => est_consistent hLS (measure_singleton_of_density hGg) hε) f

end MathlibExt.Probability.Statistics.EfficiencyWanted
