/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws
import MathlibExt.Probability.OrnsteinUhlenbeck
import MathlibExt.Probability.Distributions.ClampedLaw
import Mathlib.Tactic

/-!
# Persistence probabilities on compact time intervals

An uncountable sign test on an almost surely continuous path agrees almost surely with the
countable test on any dense sequence of times. Thus equality of finite-dimensional Gaussian
laws suffices, even when the measure is not complete. The persistence exponent is a limit,
not an assertion that the limit exists for every stationary Gaussian process.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- **Zero-barrier persistence probability.**
For a measure $P$ and a real process $X$ indexed by nonnegative times, let $P_X(T)$ be the
outer measure under $P$ of the paths satisfying $X_t\le 0$ for every $0\le t\le T$. For a
probability measure and an event measurable up to null sets, this is the probability of staying
nonpositive, including paths that touch zero.

Source: Kilian, *Persistence problems for fractional processes*,
[§2.2, (2.3), p. 23](https://tuprints.ulb.tu-darmstadt.de/server/api/core/bitstreams/2d23720a-9850-4dbc-b58f-038e13b57022/content#page=33),
for the zero-barrier probability. -/
@[expose] public noncomputable def persistenceProbability (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (T : ℝ≥0) : ℝ≥0∞ := P {ω | ∀ t ≤ T, X t ω ≤ 0}

/-- **Persistence exponent.**
Let $X$ be a real process indexed by nonnegative times under a probability measure $P$. Write
$P_X(T)\in[0,1]$ for the outer measure under $P$ of the paths on which $X_t\le 0$ throughout
$[0,T]$. The process has persistence exponent $\theta\in[0,\infty]$ if $-\log P_X(T)/T$ tends
to $\theta$ as $T\to\infty$, with $-\log 0=+\infty$.

Source: Kilian, *Persistence problems for fractional processes*,
[§2.2, Proposition 2.2, p. 24](https://tuprints.ulb.tu-darmstadt.de/server/api/core/bitstreams/2d23720a-9850-4dbc-b58f-038e13b57022/content#page=34),
for the limit defining the exponent at barrier zero, not an unconditional existence claim. -/
@[expose] public noncomputable def HasPersistenceExponent (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    [_hP : IsProbabilityMeasure P] (θ : ℝ≥0∞) : Prop :=
  Tendsto (fun T : ℝ≥0 ↦ (-(persistenceProbability X P T).log).toENNReal / T) atTop (𝓝 θ)

private lemma dense_test {T : ℝ≥0} {d : ℕ → Iic T} (hd : DenseRange d)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) :
    {ω | ∀ t ≤ T, X t ω ≤ 0} =ᵐ[P] {ω | ∀ i, X (d i) ω ≤ 0} := by
  filter_upwards [hc] with ω hω
  refine ⟨fun h i ↦ h _ (d i).2, fun h t ht ↦ ?_⟩
  exact hd.induction_on (p := fun t ↦ X t ω ≤ 0) ⟨t, ht⟩
    (isClosed_le (hω.comp continuous_subtype_val) continuous_const) h

/-- **Finite-observation approximation of persistence.** If $d_0,d_1,\ldots$ is dense in
$[0,T]$ and $X$ has almost surely continuous paths and measurable coordinates up to null sets,
then $\Pr(X_{d_j}\le0\text{ for }0\le j\le n)$ tends, as $n\to\infty$, to the probability
that $X_t\le 0$ for every $t\in[0,T]$.

Source: Kilian, *Persistence problems for fractional processes*,
[§2.1, paragraph following (2.1), p. 22](https://tuprints.ulb.tu-darmstadt.de/server/api/core/bitstreams/2d23720a-9850-4dbc-b58f-038e13b57022/content#page=32),
for passage from finite to dense observations. Gaussianity is not needed for this limit. -/
public theorem tendsto_persistenceProbability_of_dense [IsProbabilityMeasure P]
    (hm : ∀ t, AEMeasurable (X t) P) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    {T : ℝ≥0} {d : ℕ → Iic T} (hd : DenseRange d) :
    Tendsto (fun n : ℕ ↦ P {ω | ∀ i ≤ n, X (d i) ω ≤ 0}) atTop
      (𝓝 (persistenceProbability X P T)) := by
  let A (i : ℕ) := {ω | X (d i) ω ≤ 0}
  have h := tendsto_measure_iInter_le (μ := P) (s := A)
    (fun i ↦ nullMeasurableSet_le (hm _) aemeasurable_const) ⟨0, measure_ne_top _ _⟩
  have hfull : persistenceProbability X P T = P (⋂ i, A i) := by
    simpa only [persistenceProbability, A, ← Set.ofPred_forall] using
      measure_congr (dense_test hd hc)
  rw [hfull]; simpa only [A, ← Set.ofPred_forall] using h

private lemma sampled_law {Y : ℝ≥0 → Ω → ℝ} (hX : IsGaussianProcess X P)
    (hY : IsGaussianProcess Y P) (hm : ∀ t, P[X t] = P[Y t])
    (hv : ∀ s t, cov[X s, X t; P] = cov[Y s, Y t; P]) (d : ℕ → ℝ≥0) :
    IdentDistrib (fun ω i ↦ X (d i) ω) (fun ω i ↦ Y (d i) ω) P P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  apply (identDistrib_iff_forall_finset_identDistrib (X := X ∘ d) (Y := Y ∘ d)
    (.of_eval fun i ↦ hX.aemeasurable _) (.of_eval fun i ↦ hY.aemeasurable _)).2
  intro I
  exact ⟨.of_eval fun i ↦ hX.aemeasurable _, .of_eval fun i ↦ hY.aemeasurable _,
    (hX.comp_right d).map_restrict_eq_of_covariance_eq (hY.comp_right d) (fun i ↦ hm _)
      (fun i j ↦ hv _ _) I⟩

private lemma persistence_congr {Y : ℝ≥0 → Ω → ℝ} (hX : IsGaussianProcess X P)
    (hY : IsGaussianProcess Y P) (hm : ∀ t, P[X t] = P[Y t])
    (hv : ∀ s t, cov[X s, X t; P] = cov[Y s, Y t; P])
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (hc' : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (T : ℝ≥0) : persistenceProbability X P T = persistenceProbability Y P T ∧
      NullMeasurableSet {ω | ∀ t ≤ T, X t ω ≤ 0} P := by
  have : Nonempty (Iic T) := ⟨⟨T, le_rfl⟩⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Iic T)
  have hs : MeasurableSet {v : ℕ → ℝ | ∀ i, v i ≤ 0} := by
    rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun i ↦
      measurableSet_le (measurable_pi_apply i) measurable_const
  have h := sampled_law hX hY hm hv (fun i ↦ d i)
  exact ⟨(measure_congr (dense_test hd hc)).trans
    ((h.measure_mem_eq hs).trans (measure_congr (dense_test hd hc').symm)),
    (h.aemeasurable_fst.nullMeasurableSet_preimage hs).congr (dense_test hd hc).symm⟩

/-- **Sign symmetry of Gaussian persistence on a closed interval.** For a centered real Gaussian
process with almost surely continuous paths, the nonpositive-path event on $[0,T]$ is measurable
up to null sets. Its probability is both $\Pr(\sup_{t\le T}X_t\le0)$ and
$\Pr(\inf_{t\le T}X_t\ge0)$, even for singular finite-dimensional laws.

Source: Feldheim, Feldheim, Jaye, Nazarov and Nitzan, *On the probability that a stationary
Gaussian process with spectral gap remains non-negative on a long interval*,
[§§1–2, pp. 1–2](https://math.huji.ac.il/~ohadfeld/Papers/Persistence2.pdf#page=1), for the
nonnegative-path event; the sign equality here does not require stationarity or a spectral gap. -/
public theorem IsGaussianProcess.persistence_eq_extrema (hX : IsGaussianProcess X P)
    (hm : ∀ t, P[X t] = 0) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) (T : ℝ≥0) :
    NullMeasurableSet {ω | ∀ t ≤ T, X t ω ≤ 0} P ∧
      persistenceProbability X P T = P {ω | (⨆ t : Iic T, X t ω) ≤ 0} ∧
      persistenceProbability X P T = P {ω | 0 ≤ ⨅ t : Iic T, X t ω} := by
  let Y (t : ℝ≥0) (ω : Ω) := -X t ω
  have hY : IsGaussianProcess Y P := by simpa [Y] using hX.smul (fun _ ↦ (-1 : ℝ))
  have hy : ∀ t, P[X t] = P[Y t] := by intro t; simp [Y, integral_neg, hm]
  obtain ⟨he, hn⟩ := persistence_congr hX hY hy
    (fun s t ↦ by simp [Y, covariance_fun_neg_left, covariance_fun_neg_right]) hc
    (hc.mono fun ω hω ↦ hω.neg) T
  have : Nonempty (Iic T) := ⟨⟨T, le_rfl⟩⟩
  have hcompact : IsCompact (Iic T) := by
    rw [← Icc_bot]; exact isCompact_Icc
  refine ⟨hn, measure_congr ?_, he.trans (measure_congr ?_)⟩
  · filter_upwards [hc] with ω hω
    have hb := hcompact.bddAbove_image hω.continuousOn
    have hr : range (fun t : Iic T ↦ X t ω) = (fun t ↦ X t ω) '' Iic T := by ext; simp
    rw [ciSup_le_iff (hr.symm ▸ hb)]
    exact ⟨fun h t ↦ h _ t.2, fun h t ht ↦ h ⟨t, ht⟩⟩
  · filter_upwards [hc] with ω hω
    change (∀ t ≤ T, -X t ω ≤ 0) ↔ 0 ≤ _
    have hb := hcompact.bddBelow_image hω.continuousOn
    have hr : range (fun t : Iic T ↦ X t ω) = (fun t ↦ X t ω) '' Iic T := by ext; simp
    rw [le_ciInf_iff (hr.symm ▸ hb)]
    simp only [neg_nonpos]
    exact ⟨fun h t ↦ h _ t.2, fun h t ht ↦ h ⟨t, ht⟩⟩

/-- **Stationary Gaussian persistence is independent of the starting time.**
Let $X$ be a centered, unit-variance Gaussian process with stationary covariance and almost surely
continuous paths. For $a,T\ge 0$, the probability of staying nonpositive on $[a,a+T]$ equals
$P_X(T)$, the probability of staying nonpositive on $[0,T]$. This probability is at most $1/2$,
with equality at $T=0$.

Source: Feldheim, Feldheim, Jaye, Nazarov and Nitzan, *On the probability that a stationary
Gaussian process with spectral gap remains non-negative on a long interval*,
[§1, p. 1](https://math.huji.ac.il/~ohadfeld/Papers/Persistence2.pdf#page=1), for translation
invariance. -/
public theorem IsGaussianProcess.persistence_stationary (hX : IsGaussianProcess X P)
    (hm : ∀ t, P[X t] = 0) (hv : Var[X 0; P] = 1)
    (hs : ∀ a s t, cov[X (a + s), X (a + t); P] = cov[X s, X t; P])
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) (a T : ℝ≥0) :
    P {ω | ∀ s ∈ Icc a (a + T), X s ω ≤ 0} = persistenceProbability X P T ∧
      persistenceProbability X P T ≤ 1 / 2 ∧ persistenceProbability X P 0 = 1 / 2 := by
  have he := (persistence_congr (hX.comp_right (a + ·)) hX (fun s ↦ (hm _).trans (hm s).symm)
    (hs a) (hc.mono fun ω hω ↦ hω.comp (continuous_const.add continuous_id)) hc T).1
  have hzero : persistenceProbability X P 0 = P {ω | X 0 ω ≤ 0} := by
    unfold persistenceProbability
    exact congrArg P (Set.ext fun ω ↦ by simp)
  have hg := hX.hasGaussianLaw_eval 0
  have hl : HasLaw (X 0) (gaussianReal 0 1) P := ⟨hg.aemeasurable, by
    rw [hg.map_eq_gaussianReal, hm, hv]; simp⟩
  have hhalf : P {ω | X 0 ω ≤ 0} = 1 / 2 :=
    (hl.measure_eq measurableSet_Iic).trans (gaussianReal_Iic_mean_eq_half 0 one_ne_zero)
  have hsub : {ω | ∀ t ≤ T, X t ω ≤ 0} ⊆ {ω | X 0 ω ≤ 0} := fun ω h ↦ h 0 bot_le
  refine ⟨(congrArg P (Set.ext fun ω ↦ ?_)).trans he,
    (measure_mono hsub).trans_eq hhalf, hzero.trans hhalf⟩
  constructor
  · intro h s hs; exact h _ ⟨by simp, add_le_add_right hs _⟩
  · intro h s hs
    have h' := h (s - a) (tsub_le_iff_right.2 (by simpa [add_comm] using hs.2))
    simpa [add_tsub_cancel_of_le hs.1] using h'

end ProbabilityTheory
