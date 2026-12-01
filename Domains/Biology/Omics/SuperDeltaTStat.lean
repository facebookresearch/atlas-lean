/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Median
public import MathlibExt.Probability.Statistics.NormalTheoryTwoSample
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw

/-!
# Super-delta pairwise and oracle statistics

Yuhang Liu, Jinfeng Zhang and Xing Qiu, “Super-delta: a new differential gene expression
analysis procedure with robust data normalization”, *BMC Bioinformatics* **18**, 582 (2017),
<https://doi.org/10.1186/s12859-017-1992-2>. In equations (3), (7)–(12) a sample effect is
shared by every gene. Subtracting another gene removes that effect without estimating it.
Both tests use the pooled variance, not Welch's denominator. A valid test requires nonempty
groups, positive residual degrees of freedom (`m + n > 2`), and positive pooled variance.
The formulas are total outside this domain: a zero standard error gives zero, and an empty
group can even give a nonzero value. Neither supplies a usable test or p-value.

The shared-variance model yields a scale factor converging in probability to `1 / √2`.
Supplementary file 1, equation (11), has leading denominator `√(s + v)` (target pooled
variance `s`, reference variance `v`); in oracle units the factor is `√(s / (s + v))`.
`nullReference_relative_centers` gives a relative mean/median statement with explicit
hypotheses. It is not the additive `O(1/N)` assertion of (13)–(14): a fixed nonzero target
effect makes the oracle grow, so replacing its random coefficient by its limit requires
more than consistency. `conditionalMean_oracle_gap` gives a finite-sample lower bound for an
abstract pair of random variables, not a counterexample within the Gaussian model.
-/

@[expose] public section

namespace Domains.Biology.Omics.SuperDeltaTStat

open ProbabilityTheory MathlibExt.Probability.FiniteProbability

variable {G : Type*} {m n : ℕ}

/-- Add the same shift to every gene in a sample (a separate shift for each replicate). -/
def shift (X : G → Fin n → ℝ) (b : Fin n → ℝ) (i : G) (j : Fin n) : ℝ := X i j + b j

/-- Within-sample log-expression difference, target minus reference (equation (7)). -/
def delta (Y : G → Fin n → ℝ) (i k : G) (j : Fin n) : ℝ := Y i j - Y k j

/-- The entire vector of pair differences is unchanged by arbitrary sample shifts. -/
@[simp] theorem delta_shift (X : G → Fin n → ℝ) (b : Fin n → ℝ) (i k : G) :
    delta (shift X b) i k = delta X i k := by
  funext j
  exact add_sub_add_right_eq_sub _ _ _

/-- With oracle expression `μᵢ + εᵢⱼ`, equation (7) separates the mean and noise differences. -/
theorem delta_model (μ : G → ℝ) (ε : G → Fin n → ℝ) (b : Fin n → ℝ) (i k : G) (j : Fin n) :
    delta (shift (fun g r => μ g + ε g r) b) i k j = (μ i - μ k) + (ε i j - ε k j) := by
  rw [delta_shift]
  unfold delta
  ring

/-- Equation (8): test zero difference between group means of within-sample deltas. As a test,
this requires `0 < m`, `0 < n`, `2 < m + n` and positive pooled variance of the deltas. With an
empty group the totalized formula can be nonzero and has no statistical interpretation. -/
noncomputable def pairT (A : G → Fin m → ℝ) (B : G → Fin n → ℝ) (i k : G) : ℝ :=
  twoSampleTStatistic 0 (delta A i k) (delta B i k)

/-- Equation (11): the pooled test on one gene after subtracting the known sample effects.
Its statistical domain is `0 < m`, `0 < n`, `2 < m + n` and positive pooled variance of the
corrected observations. With an empty group its totalized value need not be zero. -/
noncomputable def oracleT (A : G → Fin m → ℝ) (B : G → Fin n → ℝ)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (i : G) : ℝ :=
  twoSampleTStatistic 0 (fun j => A i j - a j) (fun j => B i j - b j)

/-- Subtracting the true effects recovers the pooled test on the latent expression vectors. -/
@[simp] theorem oracleT_shift (A : G → Fin m → ℝ) (B : G → Fin n → ℝ)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (i : G) :
    oracleT (shift A a) (shift B b) a b i = twoSampleTStatistic 0 (A i) (B i) := by
  simp [oracleT, shift]

/-- No knowledge of either bias vector is needed for invariance of the whole pairwise test. -/
@[simp] theorem pairT_shift (A : G → Fin m → ℝ) (B : G → Fin n → ℝ)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (i k : G) :
    pairT (shift A a) (shift B b) i k = pairT A B i k := by simp [pairT]

private lemma mean_delta (X : G → Fin n → ℝ) (i k : G) :
    sampleMean (delta X i k) = sampleMean (X i) - sampleMean (X k) := by
  simp [sampleMean_eq_sum_div, delta, Finset.sum_sub_distrib, sub_div]

/-- The numerator of the pair test is the target's group contrast minus the reference's. -/
theorem delta_contrast (A : G → Fin m → ℝ) (B : G → Fin n → ℝ) (i k : G) :
    sampleMean (delta A i k) - sampleMean (delta B i k) =
      (sampleMean (A i) - sampleMean (B i)) - (sampleMean (A k) - sampleMean (B k)) := by
  rw [mean_delta, mean_delta]
  ring

/-- Within-group centered cross-products, pooled with the same degrees of freedom as equation (9).
This is an empirical covariance, not a population covariance of the noise. -/
noncomputable def pooledCov (A : G → Fin m → ℝ) (B : G → Fin n → ℝ) (i k : G) : ℝ :=
  (sxy (A i) (A k) + sxy (B i) (B k)) / ((m : ℝ) + n - 2)

private lemma ss_delta (X : G → Fin n → ℝ) (i k : G) :
    (∑ j, (delta X i k j - sampleMean (delta X i k)) ^ 2) =
      (∑ j, (X i j - sampleMean (X i)) ^ 2) + (∑ j, (X k j - sampleMean (X k)) ^ 2) -
        2 * sxy (X i) (X k) := by
  rw [mean_delta, sxy, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by unfold delta; ring

/-- Pooled variance of the differences keeps the empirical covariance term even for independent
population noises: the observed pooled variance need not be twice the target's variance. -/
theorem pooledVariance_delta (A : G → Fin m → ℝ) (B : G → Fin n → ℝ) (i k : G) :
    pooledVariance (delta A i k) (delta B i k) =
      pooledVariance (A i) (B i) + pooledVariance (A k) (B k) - 2 * pooledCov A B i k := by
  simp only [pooledVariance_eq_sampleMean, ss_delta, pooledCov]
  ring

/-- Equation (8) in single-gene contrasts, with the full covariance-adjusted standard error. -/
theorem pairT_eq_contrasts (A : G → Fin m → ℝ) (B : G → Fin n → ℝ) (i k : G) :
    pairT A B i k =
      ((sampleMean (A i) - sampleMean (B i)) - (sampleMean (A k) - sampleMean (B k))) /
        Real.sqrt ((pooledVariance (A i) (B i) + pooledVariance (A k) (B k) -
          2 * pooledCov A B i k) * (1 / (m : ℝ) + 1 / (n : ℝ))) := by
  unfold pairT twoSampleTStatistic
  rw [sub_zero, pooledVariance_delta]
  congr 1
  simpa only [sampleMean_eq_sum_div, Fintype.card_fin] using delta_contrast A B i k

/-- Reversing a pair changes only the sign of its statistic, including at zero standard error. -/
theorem pairT_swap (A : G → Fin m → ℝ) (B : G → Fin n → ℝ) (i k : G) :
    pairT A B k i = -pairT A B i k := by
  have hc : pooledCov A B k i = pooledCov A B i k := by
    simp only [pooledCov, sxy, mul_comm]
  rw [pairT_eq_contrasts, pairT_eq_contrasts, hc,
    add_comm (pooledVariance (A k) (B k)) (pooledVariance (A i) (B i)), ← neg_div]
  congr 1
  ring

/-- Self-pairs are zero; they are excluded when constructing the reference panel. -/
@[simp] theorem pairT_self (A : G → Fin m → ℝ) (B : G → Fin n → ℝ) (i : G) :
    pairT A B i i = 0 := by simp [pairT_eq_contrasts]

/-- Centering each sample over genes subtracts the mean effect from the target effect. In
particular the sign is minus, by equation (5), rather than the plus printed in equation (6). -/
theorem centered_contrast [Fintype G] (μA μB : G → ℝ) (i : G) :
    (μA i - sampleMean μA) - (μB i - sampleMean μB) =
      (μA i - μB i) - sampleMean (fun k => μA k - μB k) := by
  simp only [sampleMean_eq_sum_div, Finset.sum_sub_distrib, sub_div]
  ring

open MeasureTheory in
/-- The difference law for distinct genes in one sample (supplement, equation (4)). The
reference and target may have different variances; even a random shared shift cancels. -/
theorem hasLaw_delta_model {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e f : Ω → ℝ} {u v : NNReal} (he : HasLaw e (gaussianReal 0 u) P)
    (hf : HasLaw f (gaussianReal 0 v) P) (hef : IndepFun e f P) (μ ν : ℝ) (b : Ω → ℝ) :
    HasLaw (fun ω => (μ + e ω + b ω) - (ν + f ω + b ω)) (gaussianReal (μ - ν) (u + v)) P := by
  have h : HasLaw (e + -f) (gaussianReal 0 (u + v)) P :=
    ⟨he.aemeasurable.add hf.aemeasurable.neg, by
      simpa using gaussianReal_add_gaussianReal_of_indepFun hef.neg_right he (gaussianReal_neg hf)⟩
  have h' := gaussianReal_const_add h (μ - ν)
  simp only [zero_add] at h'
  exact h'.congr (ae_of_all _ fun ω => by simp only [Pi.add_apply, Pi.neg_apply]; ring)

open MeasureTheory in
/-- Population counterpart of equation (7): for independent Gaussian gene noises of equal
variance, the within-sample difference has twice that variance. The sample effect need not be
independent of the noises, or even measurable: it cancels before taking the variance. -/
theorem variance_delta_model {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e f : Ω → ℝ} {v : NNReal}
    (he : HasLaw e (gaussianReal 0 v) P) (hf : HasLaw f (gaussianReal 0 v) P)
    (hef : IndepFun e f P) (μ ν : ℝ) (b : Ω → ℝ) :
    variance (fun ω => (μ + e ω + b ω) - (ν + f ω + b ω)) P = 2 * (v : ℝ) := by
  rw [(hasLaw_delta_model he hf hef μ ν b).variance_eq, variance_id_gaussianReal]
  push_cast
  ring

/-- Trim by absolute value and then restore signed order. `drop` counts discarded references;
for a 20% trim one can use `scores.length / 5`. Absolute-value ties keep the panel order. -/
noncomputable def retainedScores (drop : ℕ) (scores : List ℝ) : List ℝ :=
  ((scores.insertionSort (fun x y => |x| ≤ |y|)).take (scores.length - drop)).insertionSort (· ≤ ·)

/-- Scaled sample median of the retained scores (equation (10)). For even size average the two
central signed scores; an empty retained panel has no median. -/
noncomputable def foldTrimMedian (drop : ℕ) (scores : List ℝ) : Option ℝ := do
  let xs := retainedScores drop scores
  let lo ← xs[(xs.length - 1) / 2]?
  let hi ← xs[xs.length / 2]?
  return Real.sqrt 2 * ((lo + hi) / 2)

/-- Comparison mean on the same retained panel, untrimmed at `drop = 0`. -/
noncomputable def foldTrimMean (drop : ℕ) (scores : List ℝ) : Option ℝ :=
  let xs := retainedScores drop scores
  if xs.isEmpty then none else some (Real.sqrt 2 * (xs.sum / xs.length))

/-- The signed scores for distinct reference genes in first-occurrence order, excluding the
 target. Deduplicating genes before scoring preserves equal scores from distinct genes. -/
noncomputable def referenceScores [DecidableEq G] (A : G → Fin m → ℝ) (B : G → Fin n → ℝ)
    (i : G) (panel : List G) : List ℝ :=
  (panel.reverse.dedup.reverse.filter (· != i)).map (pairT A B i)

/-- Appending an already represented gene leaves the ordered scores unchanged, including ties. -/
theorem referenceScores_append_repeat [DecidableEq G] (A : G → Fin m → ℝ) (B : G → Fin n → ℝ)
    (i : G) {panel : List G} {k : G} (hk : k ∈ panel) :
    referenceScores A B i (panel ++ [k]) = referenceScores A B i panel := by
  simp [referenceScores, List.reverse_append, List.dedup_cons_of_mem (List.mem_reverse.mpr hk)]

/-- Invariance of the entire score vector, hence of any deterministic summary of it. -/
@[simp] theorem referenceScores_shift [DecidableEq G] (A : G → Fin m → ℝ) (B : G → Fin n → ℝ)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (i : G) (panel : List G) :
    referenceScores (shift A a) (shift B b) i panel = referenceScores A B i panel := by
  simp [referenceScores, pairT_shift]

/-- Each of the two central retained scores comes from a non-self reference in the panel.
They coincide in odd size; in even size a pairing gene can be chosen at either middle rank,
whereas the numeric median is the midpoint. More generally this holds at every retained rank. -/
theorem exists_pairing_gene [DecidableEq G] (A : G → Fin m → ℝ) (B : G → Fin n → ℝ)
    (i : G) (panel : List G) (drop r : ℕ) {z : ℝ}
    (h : (retainedScores drop (referenceScores A B i panel))[r]? = some z) :
    ∃ k ∈ panel, k ≠ i ∧ pairT A B i k = z := by
  obtain ⟨hr, rfl⟩ := List.getElem?_eq_some_iff.mp h
  have hz := List.getElem_mem hr
  unfold retainedScores at hz
  have hm := (List.mem_insertionSort _).mp (List.mem_of_mem_take ((List.mem_insertionSort _).mp hz))
  obtain ⟨k, hk, he⟩ := List.mem_map.mp hm
  have hk' := List.mem_filter.mp hk
  exact ⟨k, by simpa using hk'.1, by simpa using hk'.2, he⟩

/-- Every entry in the reference panel has an equal vote, except excluded self-pairs and repeats:
the median is unchanged by arbitrary sample shifts in either group. -/
theorem foldTrimMedian_shift [DecidableEq G] (A : G → Fin m → ℝ) (B : G → Fin n → ℝ)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (i : G) (panel : List G) (drop : ℕ) :
    foldTrimMedian drop (referenceScores (shift A a) (shift B b) i panel) =
      foldTrimMedian drop (referenceScores A B i panel) := by rw [referenceScores_shift]

section Limits

open Filter MeasureTheory
open scoped Topology

private lemma centered_moment_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (h₂ : MemLp (X 0) 2 P)
    (hi : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sampleVar (fun i : Fin n => X i ω)) atTop
      (𝓝 (variance (X 0) P)) := by
  have h₁ := strong_law_ae_real X (h₂.integrable (by norm_num)) hi hd
  have hs : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
  have h₂' := strong_law_ae_real (fun i ω => X i ω ^ 2) h₂.integrable_sq
    (fun i j hij => (hi hij).comp hs hs) (fun i => (hd i).comp hs)
  filter_upwards [h₁, h₂'] with ω h₁ω h₂ω
  rw [variance_eq_sub h₂]
  apply (h₂ω.sub (h₁ω.pow 2)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [sampleVar, sum_sq_sub_sampleMean (fun i : Fin n => X i ω)]
  simp only [sampleMean_eq_sum_div, Fintype.card_fin]
  rw [← Fin.sum_univ_eq_sum_range (fun i => X i ω ^ 2),
    ← Fin.sum_univ_eq_sum_range (fun i => X i ω)]
  field_simp

/-- The oracle's pooled empirical variance converges almost surely to the common variance.
Both group sizes may grow at different rates. Pairwise independence and identical distribution
are needed only within each group; the groups can have different means. -/
private theorem pooledVariance_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X Y : ℕ → Ω → ℝ) (hX : MemLp (X 0) 2 P) (hY : MemLp (Y 0) 2 P)
    (hiX : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hiY : Pairwise fun i j => IndepFun (Y i) (Y j) P)
    (hdX : ∀ i, IdentDistrib (X i) (X 0) P P) (hdY : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    {v : ℝ} (hvX : variance (X 0) P = v) (hvY : variance (Y 0) P = v)
    {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun t => pooledVariance (fun i : Fin (a t) => X i ω)
      (fun j : Fin (b t) => Y j ω)) atTop (𝓝 v) := by
  filter_upwards [centered_moment_ae X hX hiX hdX, centered_moment_ae Y hY hiY hdY] with ω hx hy
  rw [hvX] at hx
  rw [hvY] at hy
  let u t := sampleVar (fun i : Fin (a t) => X i ω)
  let w t := sampleVar (fun j : Fin (b t) => Y j ω)
  have hu : Tendsto u atTop (𝓝 v) := hx.comp ha
  have hw : Tendsto w atTop (𝓝 v) := hy.comp hb
  have hsum : Tendsto (fun t => a t + b t) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_add_right (a t) (b t)) ha
  let c t := ((a t : ℝ) + b t) / ((a t : ℝ) + b t - 2)
  have hc : Tendsto c atTop (𝓝 1) := by
    simpa [c, Nat.cast_add, sub_eq_add_neg, Function.comp_def] using
      (tendsto_natCast_div_add_atTop (-2 : ℝ)).comp hsum
  have hlo : Tendsto (fun t => min (u t) (w t) * c t) atTop (𝓝 v) := by
    simpa using (hu.min hw).mul hc
  have hhi : Tendsto (fun t => max (u t) (w t) * c t) atTop (𝓝 v) := by
    simpa using (hu.max hw).mul hc
  have hbds : ∀ᶠ t in atTop, min (u t) (w t) * c t ≤
      pooledVariance (fun i : Fin (a t) => X i ω) (fun j : Fin (b t) => Y j ω) ∧
      pooledVariance (fun i : Fin (a t) => X i ω) (fun j : Fin (b t) => Y j ω) ≤
        max (u t) (w t) * c t := by
    filter_upwards [ha.eventually_ge_atTop 2, hb.eventually_ge_atTop 2] with t hat hbt
    have hA : (2 : ℝ) ≤ a t := by exact_mod_cast hat
    have hB : (2 : ℝ) ≤ b t := by exact_mod_cast hbt
    have hA' : (a t : ℝ) ≠ 0 := by linarith
    have hB' : (b t : ℝ) ≠ 0 := by linarith
    have hden : 0 < (a t : ℝ) + b t - 2 := by linarith
    have hp : pooledVariance (fun i : Fin (a t) => X i ω) (fun j : Fin (b t) => Y j ω) =
        ((a t : ℝ) * u t + b t * w t) / ((a t : ℝ) + b t - 2) := by
      simp only [pooledVariance_eq_sampleMean, u, w, sampleVar, Fintype.card_fin]
      field_simp
    rw [hp]
    simp only [c, ← mul_div_assoc, div_le_div_iff_of_pos_right hden, mul_add]
    rw [mul_comm (min (u t) (w t)) (a t : ℝ), mul_comm (min (u t) (w t)) (b t : ℝ),
      mul_comm (max (u t) (w t)) (a t : ℝ), mul_comm (max (u t) (w t)) (b t : ℝ)]
    constructor <;> gcongr
    · exact min_le_left ..
    · exact min_le_right ..
    · exact le_max_left ..
    · exact le_max_right ..
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi (hbds.mono fun _ h => h.1)
    (hbds.mono fun _ h => h.2)

private lemma mean_gaussian_sample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : ℕ} (hs : s ≠ 0) {Z : Fin s → Ω → ℝ} {μ : ℝ} {v : NNReal}
    (hZ : ∀ j, HasLaw (Z j) (gaussianReal μ v) P) :
    Integrable (fun ω => sampleMean (fun j => Z j ω)) P ∧
      (∫ ω, sampleMean (fun j => Z j ω) ∂P) = μ := by
  have hint (j : Fin s) : Integrable (Z j) P :=
    ((hZ j).memLp (memLp_id_gaussianReal' 2 (by simp))).integrable (by norm_num)
  simp only [sampleMean_eq_sum_div, Fintype.card_fin]
  refine ⟨(integrable_finsetSum _ (fun j _ => hint j)).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ (fun j _ => hint j)]
  simp only [fun j => (hZ j).integral_eq, integral_id_gaussianReal, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Freeze the target expression and integrate over an independent null reference's noise.
Its mean group contrast is zero, so the mean delta numerator is exactly the oracle numerator
(supplement, Proposition 1.3). Equal marginal means suffice; no independence within either
reference sample is needed for this identity. -/
theorem nullReference_mean_numerator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : m ≠ 0) (hn : n ≠ 0) (x : Fin m → ℝ) (y : Fin n → ℝ)
    {R : Fin m → Ω → ℝ} {S : Fin n → Ω → ℝ} {μ : ℝ} {v : NNReal}
    (hR : ∀ j, HasLaw (R j) (gaussianReal μ v) P)
    (hS : ∀ j, HasLaw (S j) (gaussianReal μ v) P) :
    (∫ ω, sampleMean (fun j => x j - R j ω) - sampleMean (fun j => y j - S j ω) ∂P) =
      sampleMean x - sampleMean y := by
  obtain ⟨h₁, h₂⟩ := mean_gaussian_sample hm hR
  obtain ⟨h₃, h₄⟩ := mean_gaussian_sample hn hS
  have sub (s : ℕ) (f g : Fin s → ℝ) : sampleMean (fun j => f j - g j) =
      sampleMean f - sampleMean g := by
    simp [sampleMean_eq_sum_div, Finset.sum_sub_distrib, sub_div]
  simp only [sub]
  have hx : Integrable (fun ω => sampleMean x - sampleMean (fun j => R j ω)) P :=
    (integrable_const (sampleMean x)).sub h₁
  have hy : Integrable (fun ω => sampleMean y - sampleMean (fun j => S j ω)) P :=
    (integrable_const (sampleMean y)).sub h₃
  rw [integral_sub hx hy, integral_sub (integrable_const (sampleMean x)) h₁,
    integral_sub (integrable_const (sampleMean y)) h₃, h₂, h₄]
  simp

/-- The population-reference standard error has variance factor `s + v`, where `s` is the
observed target variance and `v` the independent reference variance. For positive `s`, express
the leading null-reference term in the supplement's (11) in oracle units. -/
theorem nullReference_oracle_factor {s : ℝ} (hs : 0 < s) (v d h : ℝ) :
    d / (Real.sqrt (s + v) * h) = Real.sqrt (s / (s + v)) * (d / (Real.sqrt s * h)) := by
  rw [Real.sqrt_div hs.le]
  have hn := (Real.sqrt_pos.mpr hs).ne'
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination -(d * (Real.sqrt (s + v))⁻¹ * h⁻¹) * (mul_inv_cancel₀ hn)

/-- For common positive variance `v`, the null-reference oracle coefficient converges in
probability to `1 / √2`. The inputs are the two gene-expression sequences, not an assumed
limit for their pooled variance. This is a coefficient limit, not an additive error bound on
an unbounded oracle statistic. -/
theorem oracleFactor_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X Y : ℕ → Ω → ℝ) {μA μB : ℝ} {v : NNReal} (hv : v ≠ 0)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μA v) P)
    (hY : ∀ i, HasLaw (Y i) (gaussianReal μB v) P)
    (hiX : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hiY : Pairwise fun i j => IndepFun (Y i) (Y j) P)
    {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    TendstoInMeasure P (fun t ω =>
      let s := pooledVariance (fun i : Fin (a t) => X i ω) (fun j : Fin (b t) => Y j ω)
      Real.sqrt (s / (s + v))) atTop (fun _ => 1 / Real.sqrt 2) := by
  have hx := (hX 0).memLp (memLp_id_gaussianReal' 2 (by simp))
  have hy := (hY 0).memLp (memLp_id_gaussianReal' 2 (by simp))
  have h := pooledVariance_ae_tendsto X Y hx hy hiX hiY
    (fun i => (hX i).identDistrib (hX 0)) (fun i => (hY i).identDistrib (hY 0))
    ((hX 0).variance_eq.trans variance_id_gaussianReal)
    ((hY 0).variance_eq.trans variance_id_gaussianReal) ha hb
  have hpos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  apply tendstoInMeasure_of_tendsto_ae
  · intro t
    have mx (i : Fin (a t)) := (hX i).aemeasurable
    have my (j : Fin (b t)) := (hY j).aemeasurable
    apply AEMeasurable.aestronglyMeasurable
    unfold pooledVariance
    fun_prop
  · filter_upwards [h] with ω hω
    have hlim := (hω.div (hω.add_const (v : ℝ)) (by positivity)).sqrt
    have heq : (v : ℝ) / (v + v : ℝ) = 1 / 2 := by field_simp; ring
    simpa only [Pi.div_apply, heq, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
      using hlim

private lemma inv_sqrt_tangent {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    (3 * a - x) / (2 * a * Real.sqrt a) ≤ 1 / Real.sqrt x := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hp := mul_nonneg (sq_nonneg (Real.sqrt x - Real.sqrt a))
    (show 0 ≤ Real.sqrt x + 2 * Real.sqrt a by positivity)
  nlinarith only [hp, congrArg (· * Real.sqrt x) (Real.sq_sqrt hx.le),
    congrArg (· * Real.sqrt x) (Real.sq_sqrt ha.le),
    congrArg (· * Real.sqrt a) (Real.sq_sqrt ha.le)]

/-- A finite-sample lower bound for abstract random variables `Z` and `Q`, motivated by the
standardized numerator and squared denominator in supplement Lemma 1.7. Suppose `Z` and `Q`
are independent and integrable, `Q > 0` almost surely, and `1 / √Q` is integrable. If `r > 0`,
`1/r ≤ s - 1`, `s ≤ 2`, `E[Q] = 1 + s` and `E[Z] ≥ r/4`, then `E[Z/√Q]` exceeds
`E[Z]/√(2s)` by at least `1/64`. This does not instantiate `Z, Q` with the Gaussian gene
statistic or show that the bounds on the frozen target hold with nonvanishing probability
as `N → ∞`. It is not an asymptotic refutation of the paper's theorem in that model. -/
theorem conditionalMean_oracle_gap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Z Q : Ω → ℝ) (hZ : Integrable Z P) (hQ : Integrable Q P)
    (hpositive : ∀ᵐ ω ∂P, 0 < Q ω) (hrec : Integrable (fun ω => 1 / Real.sqrt (Q ω)) P)
    (hind : IndepFun Z Q P) {s r : ℝ} (hr : 0 < r) (hs : 1 / r ≤ s - 1) (hs₂ : s ≤ 2)
    (hmean : ∫ ω, Q ω ∂P = 1 + s) (hlarge : r / 4 ≤ ∫ ω, Z ω ∂P) :
    1 / 64 ≤ (∫ ω, Z ω / Real.sqrt (Q ω) ∂P) - (∫ ω, Z ω ∂P) / Real.sqrt (2 * s) := by
  have hs₁ : 1 ≤ s := by linarith [one_div_pos.mpr hr]
  let a := 1 + s
  have ha : 0 < a := by dsimp [a]; linarith
  have hj : 1 / Real.sqrt a ≤ ∫ ω, 1 / Real.sqrt (Q ω) ∂P := by
    have ht := integral_mono_ae (((integrable_const (3 * a)).sub hQ).div_const
      (2 * a * Real.sqrt a)) hrec (hpositive.mono fun ω hω => inv_sqrt_tangent ha hω)
    simp only [Pi.sub_apply] at ht
    rw [integral_div, integral_sub (integrable_const (3 * a)) hQ, hmean] at ht
    simp only [integral_const, probReal_univ, one_smul] at ht
    change (3 * a - a) / (2 * a * Real.sqrt a) ≤ _ at ht
    have he : (3 * a - a) / (2 * a * Real.sqrt a) = 1 / Real.sqrt a := by
      field_simp
      ring
    rwa [he] at ht
  have hi := hind.comp (measurable_id : Measurable (id : ℝ → ℝ))
    (show Measurable (fun x : ℝ => 1 / Real.sqrt x) by fun_prop)
  have hprod := hi.integral_fun_mul_eq_mul_integral hZ.aestronglyMeasurable
    hrec.aestronglyMeasurable
  change (∫ ω, Z ω * (1 / Real.sqrt (Q ω)) ∂P) = _ at hprod
  simp only [mul_one_div, Function.comp_apply, id_eq] at hprod
  rw [hprod]
  let u := Real.sqrt a
  let w := Real.sqrt (2 * s)
  have up : 0 < u := Real.sqrt_pos.mpr ha
  have wp : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have u₂ : u ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by dsimp [a]; linarith⟩
  have w₂ : w ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have huv : (w - u) * (w + u) = s - 1 := by
    nlinarith only [Real.sq_sqrt ha.le, Real.sq_sqrt (show 0 ≤ 2 * s by linarith)]
  have hden : u * w * (w + u) ≤ 16 := by
    calc u * w * (w + u) ≤ 2 * 2 * (2 + 2 : ℝ) := by gcongr
      _ = 16 := by norm_num
  have hid : 1 / u - 1 / w = (s - 1) / (u * w * (w + u)) := by
    rw [← huv]
    field_simp
  have hgap : 1 / (16 * r) ≤ 1 / u - 1 / w := by
    rw [hid, div_le_div_iff₀ (by positivity) (by positivity)]
    have hh := (div_le_iff₀ hr).mp hs
    nlinarith
  have hz : 0 ≤ ∫ ω, Z ω ∂P := by linarith
  calc
    1 / 64 = (r / 4) * (1 / (16 * r)) := by field_simp; ring
    _ ≤ (∫ ω, Z ω ∂P) * (1 / u - 1 / w) :=
      mul_le_mul hlarge hgap (by positivity) hz
    _ ≤ _ := by
      change _ ≤ (∫ ω, Z ω ∂P) * _ - (∫ ω, Z ω ∂P) / w
      rw [mul_sub, mul_one_div, mul_one_div]
      exact sub_le_sub_right (by simpa only [u, mul_one_div] using
        mul_le_mul_of_nonneg_left hj hz) _

private lemma median_tendsto_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℕ → Ω → ℝ} (hm : ∀ t, AEMeasurable (F t) P) {c : ℝ}
    (hlim : TendstoInMeasure P F atTop (fun _ => c)) {med : ℕ → ℝ}
    (hmed : ∀ t, IsMedian (P.map (F t)) (med t)) : Tendsto med atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := (tendstoInMeasure_iff_measureReal_dist.mp hlim ε hε).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [ht] with t ht
  let E := {ω | ε ≤ dist (F t ω) c}
  change P.real E < 1 / 2 at ht
  have hlo := (hmed t).1
  have hhi := (hmed t).2
  change 1 / 2 ≤ (P.map (F t)).real {x | x ≤ med t} at hlo
  change 1 / 2 ≤ (P.map (F t)).real {x | med t ≤ x} at hhi
  rw [← (hasLaw_map (hm t)).measureReal_eq (p := (· ≤ med t)) measurableSet_Iic] at hlo
  rw [← (hasLaw_map (hm t)).measureReal_eq (p := (med t ≤ ·)) measurableSet_Ici] at hhi
  rw [Real.dist_eq, abs_lt]
  constructor
  · by_contra! h
    have hsub : {ω | F t ω ≤ med t} ⊆ E := fun ω hω => by
      change ε ≤ dist (F t ω) c
      rw [Real.dist_eq]
      change F t ω ≤ med t at hω
      linarith [neg_le_abs (F t ω - c)]
    exact ht.not_ge (hlo.trans (measureReal_mono hsub))
  · by_contra! h
    have hsub : {ω | med t ≤ F t ω} ⊆ E := fun ω hω => by
      change ε ≤ dist (F t ω) c
      rw [Real.dist_eq]
      change med t ≤ F t ω at hω
      linarith [le_abs_self (F t ω - c)]
    exact ht.not_ge (hhi.trans (measureReal_mono hsub))

/-- A relative oracle approximation for a fixed nonzero target effect, after freezing the target
trajectory. `R, S` vary under the reference law. For a null reference its group contrast tends
to zero; the target and paired pooled variances tend to `v` and `2v`. Under those strong-law
inputs the median of the pair/oracle ratios tends to `1 / √2`. The mean does too under an
integrable envelope. This asserts neither an additive approximation nor an `O(1/N)` rate. -/
theorem nullReference_relative_centers {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (x : ∀ t, Fin (a t) → ℝ) (y : ∀ t, Fin (b t) → ℝ)
    (R : ∀ t, Ω → Fin (a t) → ℝ) (S : ∀ t, Ω → Fin (b t) → ℝ)
    (hR : ∀ t j, AEMeasurable (fun ω => R t ω j) P)
    (hS : ∀ t j, AEMeasurable (fun ω => S t ω j) P) {d v : ℝ} (hd : d ≠ 0) (hv : 0 < v)
    (hx : Tendsto (fun t => sampleMean (x t) - sampleMean (y t)) atTop (𝓝 d))
    (hs : Tendsto (fun t => pooledVariance (x t) (y t)) atTop (𝓝 v))
    (hk : ∀ᵐ ω ∂P, Tendsto (fun t => sampleMean (R t ω) - sampleMean (S t ω)) atTop (𝓝 0))
    (hpair : ∀ᵐ ω ∂P, Tendsto (fun t => pooledVariance (x t - R t ω) (y t - S t ω))
      atTop (𝓝 (2 * v))) :
    let ratio t ω := twoSampleTStatistic 0 (x t - R t ω) (y t - S t ω) /
      twoSampleTStatistic 0 (x t) (y t)
    (∀ med : ℕ → ℝ, (∀ t, IsMedian (P.map (ratio t)) (med t)) →
      Tendsto med atTop (𝓝 (1 / Real.sqrt 2))) ∧
    (∀ bound : Ω → ℝ, Integrable bound P → (∀ t, ∀ᵐ ω ∂P, ‖ratio t ω‖ ≤ bound ω) →
      Tendsto (fun t => ∫ ω, ratio t ω ∂P) atTop (𝓝 (1 / Real.sqrt 2))) := by
  intro ratio
  have hm t : AEMeasurable (ratio t) P := by
    dsimp [ratio, twoSampleTStatistic, pooledVariance]
    fun_prop
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun t => ratio t ω) atTop (𝓝 (1 / Real.sqrt 2)) := by
    filter_upwards [hk, hpair] with ω hkω hpω
    have h := ((hx.sub hkω).div hx hd).mul (hs.sqrt.div hpω.sqrt (by positivity))
    have he : (d - 0) / d * (Real.sqrt v / Real.sqrt (2 * v)) = 1 / Real.sqrt 2 := by
      rw [sub_zero, div_self hd, one_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    rw [he] at h
    apply h.congr'
    filter_upwards [ha.eventually_ge_atTop 1, hb.eventually_ge_atTop 1] with t hat hbt
    have h1 : (0 : ℝ) < a t := Nat.cast_pos.mpr hat
    have h2 : (0 : ℝ) < b t := Nat.cast_pos.mpr hbt
    have h3 : (0 : ℝ) < 1 / (a t : ℝ) + 1 / (b t : ℝ) := by positivity
    dsimp only [ratio, Pi.mul_apply, Pi.div_apply, Pi.sub_apply, twoSampleTStatistic]
    simp only [Real.sqrt_mul' _ h3.le, sampleMean_eq_sum_div, Fintype.card_fin,
      Finset.sum_sub_distrib, sub_div (∑ j, x t j) (∑ j, R t ω j),
      sub_div (∑ j, y t j) (∑ j, S t ω j), sub_zero]
    generalize (∑ i, x t i) / (a t : ℝ) = A
    generalize (∑ i, y t i) / (b t : ℝ) = B
    generalize (∑ i, R t ω i) / (a t : ℝ) = C
    generalize (∑ i, S t ω i) / (b t : ℝ) = D
    rw [show A - C - (B - D) = (A - B) - (C - D) by ring]
    rw [div_div_div_comm, mul_div_mul_right _ _ (Real.sqrt_pos.mpr h3).ne', div_div_eq_mul_div]
    ring
  constructor
  · exact fun med hmed => median_tendsto_const hm
      (tendstoInMeasure_of_tendsto_ae (fun t => (hm t).aestronglyMeasurable) hlim) hmed
  · intro bound hint hbound
    simpa using tendsto_integral_of_dominated_convergence bound
      (fun t => (hm t).aestronglyMeasurable) hint hbound hlim

end Limits

end Domains.Biology.Omics.SuperDeltaTStat
