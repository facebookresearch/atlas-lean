/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.HasLaw
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Notation
public import MathlibExt.Probability.Quantile
public import MathlibExt.Probability.Statistics.UStatistic

/-!
# Kendall's tau for a truncated Gaussian copula

The observation is zero at and below a positive cutoff; above it the value is retained, not
shifted or sampled conditionally. Kendall's tau-a averages the sign product over *all* pairs.
In particular, a tie contributes zero, not a deletion from the denominator.

Source: G. Yoon, I. Gaynanova and C. L. Müller, *Microbial Networks in SPRING*, Frontiers in
Genetics 10:516 (2019), §2.1, Definitions 1–2, Theorem 1 and Remark 1,
doi:10.3389/fgene.2019.00516.
-/

@[expose] public section

namespace ProbabilityTheory.TruncatedGaussianCopula

open MeasureTheory Set Matrix

noncomputable section

/-- Retain a value strictly above the cutoff, and report zero otherwise. -/
def observe (c u : ℝ) : ℝ := if c < u then u else 0

/-- Possible observed values lie in `{0} ∪ (c, ∞)`. This is a range statement, not a
claim that the topological support excludes the boundary `c`. -/
theorem observe_mem (c u : ℝ) : observe c u = 0 ∨ c < observe c u := by
  by_cases h : c < u <;> simp [observe, h]

/-- The preimage of the zero atom includes the cutoff itself. -/
theorem observe_eq_zero_iff {c u : ℝ} (hc : 0 < c) : observe c u = 0 ↔ u ≤ c := by
  by_cases h : c < u
  · simp [observe, h, (hc.trans h).ne', not_le.mpr h]
  · simp [observe, h, le_of_not_gt h]

/-- A win means the winning value survived truncation and exceeded the other raw value. -/
theorem observe_lt_iff {c u v : ℝ} (hc : 0 < c) :
    observe c u < observe c v ↔ c < v ∧ u < v := by
  unfold observe
  split_ifs <;> constructor <;> intro h <;> (try constructor) <;> linarith

/-- Remark 1: express a signed observed comparison as the difference of two latent win
indicators. This also covers one zero, two zeros, and equal positive values. -/
theorem sign_observe_sub {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ} (hf : StrictMono f) (u v : ℝ) :
    Real.sign (observe c u - observe c v) =
      (if f c < f u ∧ f v < f u then (1 : ℝ) else 0) -
      (if f c < f v ∧ f u < f v then 1 else 0) := by
  simp only [hf.lt_iff_lt, Real.sign, sub_neg, sub_pos, observe_lt_iff hc]
  split_ifs <;> grind

/-- The raw vector's coordinatewise increasing transforms have a centered Gaussian law
with a positive semidefinite, unit-diagonal covariance matrix (Definition 1). -/
structure IsCopulaLaw {p : ℕ} (P : Measure (Fin p → ℝ)) (f : Fin p → ℝ → ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) : Prop where
  strictMono : ∀ j, StrictMono (f j)
  posSemidef : S.PosSemidef
  diag_one : ∀ j, S j j = 1
  gaussian : HasLaw (fun u : Fin p → ℝ => WithLp.toLp 2 (fun j => f j (u j)))
    (multivariateGaussian 0 S) P

/-- Each transformed coordinate has the standard normal law. -/
theorem IsCopulaLaw.marginal {p : ℕ} {P f S} (h : IsCopulaLaw (p := p) P f S) (j : Fin p) :
    HasLaw (fun u => f j (u j)) (gaussianReal 0 1) P := by
  have he := (measurePreserving_eval_multivariateGaussian (μ := 0) h.posSemidef (i := j)).hasLaw
  simpa [Function.comp_def, h.diag_one] using he.comp h.gaussian

/-- Probability of the atom at zero: `Φ(fⱼ(c))`, not `Φ(c)` in general. -/
theorem IsCopulaLaw.prob_zero {p : ℕ} {P f S} (h : IsCopulaLaw (p := p) P f S) (j : Fin p)
    {c : ℝ} (hc : 0 < c) :
    P.real {u | observe c (u j) = 0} = cdf (gaussianReal 0 1) (f j c) := by
  rw [cdf_eq_real]
  simpa only [observe_eq_zero_iff hc, (h.strictMono j).le_iff_le, Set.Iic] using
    (h.marginal j).measureReal_eq (p := fun z => z ≤ f j c) measurableSet_Iic

/-- For each finite latent cutoff the zero event really has positive mass. -/
theorem IsCopulaLaw.prob_zero_pos {p : ℕ} {P f S} (h : IsCopulaLaw (p := p) P f S) (j : Fin p)
    {c : ℝ} (hc : 0 < c) : 0 < P.real {u | observe c (u j) = 0} := by
  rw [h.prob_zero j hc, cdf_eq_real, measureReal_def]
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro hz
  have hv := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero hz
  simp at hv

/-- Every nonzero singleton has probability zero; no density assumption on the raw scale
is needed or asserted. -/
theorem IsCopulaLaw.measure_singleton_of_ne_zero {p : ℕ} {P f S}
    (h : IsCopulaLaw (p := p) P f S) (j : Fin p) (c : ℝ) {a : ℝ} (ha : a ≠ 0) :
    P {u | observe c (u j) = a} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (v := 1) one_ne_zero
  have hz := (h.marginal j).measure_eq (p := fun z => z = f j a) (measurableSet_singleton _)
  apply measure_mono_null (t := {u | f j (u j) = f j a}) _ (hz.trans (measure_singleton _))
  intro u hu
  change observe c (u j) = a at hu
  unfold observe at hu
  split at hu
  · exact congrArg (f j) hu
  · exact (ha hu.symm).elim

/-- The entire observed CDF: zero on negative arguments, constant from zero through `c`,
and the untruncated CDF above `c`. No positive atom is introduced at the cutoff. -/
theorem IsCopulaLaw.observed_cdf {p : ℕ} {P f S} (h : IsCopulaLaw (p := p) P f S) (j : Fin p)
    {c : ℝ} (hc : 0 < c) (x : ℝ) :
    P.real {u | observe c (u j) ≤ x} =
      if x < 0 then 0 else cdf (gaussianReal 0 1) (f j (max c x)) := by
  split_ifs with hx
  · have he : {u : Fin p → ℝ | observe c (u j) ≤ x} = ∅ := by
      ext u
      rcases observe_mem c (u j) with hu | hu <;> simp_all; linarith
    simp [he]
  · have he : {u : Fin p → ℝ | observe c (u j) ≤ x} = {u | u j ≤ max c x} := by
      ext u
      simp only [Set.mem_ofPred_eq, observe, le_max_iff]
      split_ifs <;> grind
    rw [he, cdf_eq_real]
    simpa only [(h.strictMono j).le_iff_le, Set.Iic] using
      (h.marginal j).measureReal_eq (p := fun z => z ≤ f j (max c x)) measurableSet_Iic

/-- The topological support is `{0} ∪ [c,∞)`: the cutoff belongs to the support even though
it cannot be observed. Strict increase and full Gaussian support give positive mass to every
nonempty open interval above the cutoff, without assuming a density on the observed scale. -/
theorem IsCopulaLaw.support_observed {p : ℕ} {P f S} (h : IsCopulaLaw (p := p) P f S)
    (j : Fin p) {c : ℝ} (hc : 0 < c) :
    (P.map (fun u => observe c (u j))).support = {0} ∪ Ici c := by
  let X := fun u : Fin p → ℝ => observe c (u j)
  let ν := P.map X
  have hm : Measurable X := Measurable.ite
    (measurableSet_lt measurable_const (measurable_pi_apply j)) (measurable_pi_apply j)
    measurable_const
  have hI (a b : ℝ) (hab : a < b) : 0 < P {u | a < u j ∧ u j < b} := by
    have hz := (h.marginal j).measure_eq (p := fun z => f j a < z ∧ z < f j b) measurableSet_Ioo
    simp only [(h.strictMono j).lt_iff_lt] at hz
    rw [hz]
    apply pos_iff_ne_zero.mpr
    intro hn
    have hv := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero hn
    change volume (Ioo (f j a) (f j b)) = 0 at hv
    exact (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr (h.strictMono j hab))))
      (Real.volume_Ioo ▸ hv)
  change ν.support = _
  apply le_antisymm
  · have hcl : IsClosed (({0} : Set ℝ) ∪ Ici c) := isClosed_singleton.union isClosed_Ici
    apply Measure.support_subset_of_isClosed hcl
    apply (mem_ae_map_iff hm.aemeasurable hcl.measurableSet).2
    apply Filter.Eventually.of_forall
    intro u
    exact (observe_mem c (u j)).imp (fun h0 => h0) (fun hp => hp.le)
  · apply union_subset
    · apply singleton_subset_iff.mpr
      rw [Measure.mem_support_iff_forall]
      intro U hU
      apply lt_of_lt_of_le _ (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
      change 0 < P.map X {0}
      rw [Measure.map_apply hm (measurableSet_singleton _)]
      apply pos_iff_ne_zero.mpr
      intro hz
      have hr := h.prob_zero_pos j hc
      change P {u | observe c (u j) = 0} = 0 at hz
      simp [measureReal_def, hz] at hr
    · intro x hx
      rw [Measure.mem_support_iff_forall]
      intro U hU
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
      have hi : Ioo x (x + ε) ⊆ U := by
        intro y hy
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1.le)]
        linarith [hy.2]
      apply lt_of_lt_of_le _ (measure_mono hi)
      change 0 < P.map X (Ioo x (x + ε))
      rw [Measure.map_apply hm measurableSet_Ioo]
      apply lt_of_lt_of_le (hI x (x + ε) (by linarith))
      apply measure_mono
      intro u hu
      have hcu : c < u j := lt_of_le_of_lt hx hu.1
      simpa [X, observe, hcu] using hu

/-- Joint law of the two observed coordinates. The cutoffs are on the raw scale. -/
def observedLaw {p : ℕ} (P : Measure (Fin p → ℝ)) (j k : Fin p) (c d : ℝ) : Measure (ℝ × ℝ) :=
  P.map fun u => (observe c (u j), observe d (u k))

/-- An observed pair is a genuine probability law, including when both coordinates have atoms. -/
instance {p : ℕ} (P : Measure (Fin p → ℝ)) [IsProbabilityMeasure P] (j k : Fin p) (c d : ℝ) :
    IsProbabilityMeasure (observedLaw P j k c d) := by
  have hm (a : ℝ) (i : Fin p) : Measurable fun u : Fin p → ℝ => observe a (u i) :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
      (measurable_pi_apply i) measurable_const
  exact (Measure.isProbabilityMeasure_map_iff ((hm c j).prodMk (hm d k)).aemeasurable).2
    inferInstance

/-- The symmetric sign-product kernel on two bivariate observations. -/
def tauKernel (x : Fin 2 → ℝ × ℝ) : ℝ :=
  Real.sign ((x 0).1 - (x 1).1) * Real.sign ((x 0).2 - (x 1).2)

/-- Population Kendall tau-a: the expectation of the kernel under two independent copies. -/
def populationTau (ν : Measure (ℝ × ℝ)) : ℝ := ∫ x, tauKernel x ∂(Measure.pi fun _ => ν)

/-- Unbiasedness of the sample tau-a for `n ≥ 2`. The degree-two U-statistic averages over
ordered distinct indices, equivalently twice the sum over `i < j` divided by `n(n-1)`. -/
theorem mean_sampleTau {n : ℕ} (hn : 2 ≤ n) (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] :
    ∫ x, uStatistic tauKernel x ∂(Measure.pi fun _ : Fin n => ν) = populationTau ν := by
  apply integral_uStatistic hn
  have ms : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const)
  apply Integrable.of_bound (C := 1)
  · apply Measurable.aestronglyMeasurable
    exact (ms.comp (((measurable_pi_apply 0).fst).sub (measurable_pi_apply 1).fst)).mul
      (ms.comp (((measurable_pi_apply 0).snd).sub (measurable_pi_apply 1).snd))
  · apply Filter.Eventually.of_forall
    intro x
    unfold tauKernel
    rcases Real.sign_apply_eq ((x 0).1 - (x 1).1) with h | h | h <;>
      rcases Real.sign_apply_eq ((x 0).2 - (x 1).2) with g | g | g <;> simp [h, g]

/-- Covariance for opposite winners: the two selected levels come from different draws. -/
def sigmaA (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let q := 1 / Real.sqrt 2
  !![1, 0, q, -r*q; 0, 1, -r*q, q; q, -r*q, 1, -r; -r*q, q, -r, 1]

/-- Covariance for concordant winners: both selected levels come from the same draw. -/
def sigmaB (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let q := 1 / Real.sqrt 2
  !![1, r, q, r*q; r, 1, r*q, q; q, r*q, 1, r; r*q, q, r, 1]

/-- A four-dimensional lower-orthant Gaussian probability at `(-a, -b, 0, 0)`. -/
def thresholdCdf (S : Matrix (Fin 4) (Fin 4) ℝ) (a b : ℝ) : ℝ :=
  (multivariateGaussian 0 S).real {z | z 0 ≤ -a ∧ z 1 ≤ -b ∧ z 2 ≤ 0 ∧ z 3 ≤ 0}

/-- Theorem 1's bridge: twice the concordant orthant probability minus twice the discordant
one. `a` and `b` are transformed cutoffs, not raw cutoffs. Its correlation domain is `[-1,1]`. -/
def bridge (a b r : ℝ) : ℝ := 2 * thresholdCdf (sigmaB r) a b - 2 * thresholdCdf (sigmaA r) a b

/-- Both four-dimensional covariance matrices are genuine PSD matrices, even at the singular
correlations `±1`. They are the Gram matrices of the selected levels and scaled differences
of two independent Gaussian pairs. -/
theorem bridge_matrices_posSemidef {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) :
    (sigmaA r).PosSemidef ∧ (sigmaB r).PosSemidef := by
  let q : ℝ := 1 / Real.sqrt 2
  have hq : q ^ 2 = 1 / 2 := by
    dsimp [q]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  let w := Real.sqrt (1 - r ^ 2)
  have hw : w ^ 2 = 1 - r ^ 2 := by
    apply Real.sq_sqrt
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hr.1)]
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1,0,0,0; 0,0,r,w; q,0,-q,0; -r*q,-w*q,r*q,w*q]
  let B : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1,0,0,0; r,w,0,0; q,0,-q,0; r*q,w*q,-r*q,-w*q]
  have ha : A * Aᴴ = sigmaA r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, sigmaA, show 1 / Real.sqrt 2 = q from rfl, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_four] <;> ring_nf <;> simp [hw, hq] <;> ring
  have hb : B * Bᴴ = sigmaB r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, sigmaB, show 1 / Real.sqrt 2 = q from rfl, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_four] <;> ring_nf <;> simp [hw, hq] <;> ring
  exact ⟨ha ▸ Matrix.posSemidef_self_mul_conjTranspose A,
    hb ▸ Matrix.posSemidef_self_mul_conjTranspose B⟩

/-- Independent latent coordinates give zero bridge for arbitrary finite thresholds. -/
theorem bridge_zero (a b : ℝ) : bridge a b 0 = 0 := by simp [bridge, sigmaA, sigmaB]

/-- The sample zero fraction is an unbiased estimate of `Φ(fⱼ(c))`. This justifies the
moment used before applying the inverse normal CDF, not unbiasedness of that inverse. -/
theorem IsCopulaLaw.mean_zeroFraction {p n : ℕ} (hn : 0 < n) {P f S}
    [IsProbabilityMeasure P] (h : IsCopulaLaw (p := p) P f S) (j : Fin p) {c : ℝ} (hc : 0 < c) :
    ∫ u : Fin n → Fin p → ℝ,
      ((Finset.univ.filter fun i => observe c (u i j) = 0).card : ℝ) / n
      ∂(Measure.pi fun _ => P) = cdf (gaussianReal 0 1) (f j c) := by
  let A : Set (Fin p → ℝ) := {z | observe c (z j) = 0}
  have hA : MeasurableSet A := by
    simpa only [A, observe_eq_zero_iff hc] using
      (measurableSet_le (measurable_pi_apply j) (measurable_const (a := c)))
  let g := A.indicator (fun _ => (1 : ℝ))
  have hg : Integrable g P := (integrable_const _).indicator hA
  have hg' : ∫ z, g z ∂P = P.real A := by
    simp [g, integral_indicator_const _ hA]
  have e (u : Fin n → Fin p → ℝ) : ((Finset.univ.filter fun i => observe c (u i j) = 0).card : ℝ)
      = ∑ i, g (u i) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : observe c (u i j) = 0 <;> simp [g, A, hi]
  simp_rw [e, integral_div]
  have hi (i : Fin n) : Integrable (fun u : Fin n → Fin p → ℝ => g (u i))
      (Measure.pi fun _ => P) :=
    (measurePreserving_eval (fun _ : Fin n => P) i).integrable_comp_of_integrable hg
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
  have ev (i : Fin n) : (∫ u : Fin n → Fin p → ℝ, g (u i) ∂(Measure.pi fun _ => P)) = P.real A :=
    ((measurePreserving_eval (fun _ : Fin n => P) i).hasLaw.integral_comp
      hg.aestronglyMeasurable).trans hg'
  simp only [ev, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  exact h.prob_zero j hc

/-- Finite moment estimate of the latent cutoff from the fraction of *exact* zeros.
A sample with no zeros, only zeros, or no observations has no finite inverse-normal estimate. -/
def thresholdEstimate {n : ℕ} (x : Fin n → ℝ) : Option ℝ :=
  let k := (Finset.univ.filter fun i => x i = 0).card
  if 0 < k ∧ k < n then some (cdfQuantile (gaussianReal 0 1) ((k : ℝ) / n)) else none

/-- With thresholds fixed and the observed tau in the attainable range, strict increase makes
the inverse the unique least-squares fit. No inverse is claimed outside the image. -/
theorem unique_fit_on_image {a b t : ℝ} {D : Set ℝ} (hm : StrictMonoOn (bridge a b) D)
    (ht : t ∈ bridge a b '' D) :
    ∃! r, r ∈ D ∧ ∀ s ∈ D,
      (bridge a b r - t) ^ 2 ≤ (bridge a b s - t) ^ 2 := by
  obtain ⟨r, hr, rfl⟩ := ht
  refine ⟨r, ⟨hr, fun s _ => by simpa using sq_nonneg (bridge a b s - bridge a b r)⟩, ?_⟩
  intro s hs
  apply hm.injOn hs.1 hr
  have he := hs.2 r hr
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0)] at he
  nlinarith [sq_nonneg (bridge a b s - bridge a b r)]

end

end ProbabilityTheory.TruncatedGaussianCopula
