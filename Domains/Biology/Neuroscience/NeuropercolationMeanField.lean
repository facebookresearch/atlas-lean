/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialEventCount
public import Mathlib.Probability.Distributions.Poisson.Basic
import MathlibExt.Probability.Distributions.PoissonBinomial
import MathlibExt.Probability.Distributions.PoissonCountSplitting
import MathlibExt.Probability.Statistics.ExactTests.BinomialTest
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The annealed closed-neighborhood threshold map

At nonnegative long-edge intensity `r` and activity `x ∈ [0,1]`, a site samples a number
of extra neighbors with Poisson law of mean `r`. Given that number, the four lattice neighbors,
the center itself,
and all extra neighbors are independently active with probability `x`. A site activates if at
least `k` of these bits are active. This is a one-step annealed law; it does not describe
activation on a fixed finite graph.

Source: Janson, Kozma, Ruszinkó and Sokolov, *A modified bootstrap percolation on a random
graph coupled with a lattice*, §5, equations (5.2)–(5.4), (5.11), Proposition 2(iv),
<https://arxiv.org/abs/1507.07997v3>. See also Kozma, Baars and Geld, §3.1,
<https://doi.org/10.3389/fnsys.2021.784404>.
-/

public section

namespace Domains.Biology.Neuroscience.NeuropercolationMeanField

open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped NNReal Topology unitInterval

/-- For nonnegative intensity `r` and `x ∈ [0,1]`, the probability of meeting threshold `k`:
conditional on `n` Poisson extras, count `n + 5` independent activity bits, including the center.
At other real inputs this integral is not assigned a probability interpretation. -/
@[expose] noncomputable def step (r : ℝ≥0) (k : ℕ) (x : ℝ) : ℝ :=
  ∫ n, binomTail (n + 5) k x ∂poissonMeasure r

/-- For nonnegative Poisson intensity, mutually independent measurable activity events on each
degree fiber, all of probability `x ∈ [0,1]`, give the annealed update when averaged over degree.
The index set includes four neighbors and the center in addition to the `n` extra neighbors. -/
theorem step_eq_average_event {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (r : ℝ≥0) (k : ℕ) (x : I) (μ : ∀ n, Measure (Ω n))
    (E : ∀ n, Fin (n + 5) → Set (Ω n)) (hm : ∀ n i, MeasurableSet (E n i))
    (hi : ∀ n, iIndepSet (E n) (μ n)) (hp : ∀ n i, (μ n).real (E n i) = x) :
    step r k x = ∫ n, (μ n).real {ω | k ≤ {i | ω ∈ E n i}.ncard} ∂poissonMeasure r := by
  simp only [step, fun n => (hi n).measureReal_le_ncard (hm n) (hp n) k]

/-- For `x ∈ [0,1]`, every binomial upper tail `binomTail n k x` lies in `[0,1]`. -/
private theorem binomTail_mem_Icc (n k : ℕ) (x : I) : binomTail n k x ∈ Icc (0 : ℝ) 1 := by
  rw [← MathlibExt.Probability.Statistics.ExactTests.upperTail_binomial]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

private theorem conditional_integrable (r : ℝ≥0) (a k : ℕ) (x : I) :
    Integrable (fun n => binomTail (n + a) k x) (poissonMeasure r) := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun n => ?_)
  obtain ⟨h0, h1⟩ := binomTail_mem_Icc (n + a) k x
  rwa [Real.norm_of_nonneg h0]

/-- For any nonnegative intensity and activity probability in `[0,1]`, the annealed update
again belongs to `[0,1]`, at every natural threshold. -/
theorem step_mem (r : ℝ≥0) (k : ℕ) (x : I) : step r k x ∈ Icc (0 : ℝ) 1 := by
  unfold step
  constructor
  · exact integral_nonneg fun n => (binomTail_mem_Icc (n + 5) k x).1
  · calc
      _ ≤ ∫ _ : ℕ, (1 : ℝ) ∂poissonMeasure r :=
        integral_mono (conditional_integrable r 5 k x) (integrable_const _) fun n =>
          (binomTail_mem_Icc (n + 5) k x).2
      _ = 1 := by simp

private theorem local_trial (n k : ℕ) (p : ℝ) :
    binomTail (n + 1) k p = p * binomTail n (k - 1) p + (1 - p) * binomTail n k p := by
  cases k with
  | zero => simp [binomTail_zero]
  | succ k =>
    let q : Fin n → ℝ := fun _ => p
    have hc : Fin.cons p q = fun _ => p := by funext i; exact Fin.cases rfl (fun _ => rfl) i
    have h := poissonBinomialTail_cons_succ p q k
    rw [hc] at h
    have a := poissonBinomialTail_eq_add q k
    simp only [q, poissonBinomialTail, poissonBinomialPMF_const] at h a
    simp only [Nat.add_one_sub_one, binomTail]
    linear_combination h - p * a

/-- Given nonnegative Poisson intensity and `x ∈ [0,1]`, conditioning on the center leaves
four local neighbors and the Poisson extras: an active center reduces the threshold by one
(truncated at zero), while an inactive center leaves it unchanged. -/
theorem step_condition_center (r : ℝ≥0) (k : ℕ) (x : I) :
    step r k x = x.val * (∫ n, binomTail (n + 4) (k - 1) x ∂poissonMeasure r) +
      (1 - x.val) * (∫ n, binomTail (n + 4) k x ∂poissonMeasure r) := by
  unfold step
  simp_rw [show ∀ n, binomTail (n + 5) k x = _ from fun n => local_trial (n + 4) k x]
  rw [integral_add ((conditional_integrable r 4 (k - 1) x).const_mul _)
    ((conditional_integrable r 4 k x).const_mul _), integral_const_mul, integral_const_mul]

private theorem separate_five (n k : ℕ) (x : ℝ) :
    binomTail (n + 5) k x = ∑ i ∈ range 6,
      ((5 : ℕ).choose i * x ^ i * (1 - x) ^ (5 - i)) * binomTail n (k - i) x := by
  rw [local_trial (n + 4)]
  simp only [local_trial (n + 3), local_trial (n + 2), local_trial (n + 1), local_trial n,
    Nat.sub_sub, sum_range_succ, range_zero, sum_empty]
  norm_num [Nat.choose, Nat.reduceAdd]
  ring

private theorem extra_tail (r : ℝ≥0) (x : I) (h : ℕ) :
    (∫ n, binomTail n h x ∂poissonMeasure r) =
      1 - ∑ j ∈ range h, (poissonMeasure (unitInterval.toNNReal x * r)).real {j} := by
  let κ := Kernel.ofFunOfCountable (fun n => binomial n x)
  let _ : IsMarkovKernel κ := ⟨fun n => inferInstanceAs (IsProbabilityMeasure (binomial n x))⟩
  let μ := (poissonMeasure r).compProd κ
  let ν := poissonMeasure (unitInterval.toNNReal x * r)
  have hm : μ.map Prod.snd = ν := by
    have hs := congrArg (Measure.map Prod.fst) (poissonBinomialSplit_eq_prod r x)
    rw [poissonBinomialSplit, Measure.map_map measurable_fst (measurable_of_countable _),
      Measure.map_fst_prod, measure_univ, one_smul] at hs
    exact hs
  let s : Set ℕ := Ici h
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  have hI : Integrable (fun z : ℕ × ℕ => s.indicator (1 : ℕ → ℝ) z.2) μ := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with z
    by_cases hz : z.2 ∈ s <;> simp [hz]
  calc
    _ = ∫ n, ∫ j, s.indicator (1 : ℕ → ℝ) j ∂κ n ∂poissonMeasure r := by
      apply integral_congr_ae
      filter_upwards with n
      rw [integral_indicator_one hs]
      exact (MathlibExt.Probability.Statistics.ExactTests.upperTail_binomial n h x).symm
    _ = ∫ z, s.indicator (1 : ℕ → ℝ) z.2 ∂μ := (Measure.integral_compProd hI).symm
    _ = ν.real s := by
      rw [← hm, ← integral_indicator_one hs]
      exact (integral_map (f := s.indicator (1 : ℕ → ℝ)) measurable_snd.aemeasurable
        (Measurable.of_discrete.aestronglyMeasurable)).symm
    _ = _ := by
      have he : s = (↑(range h) : Set ℕ)ᶜ := by ext j; simp [s]
      rw [he, probReal_compl_eq_one_sub (MeasurableSet.of_discrete), sum_measureReal_singleton]

/-- For nonnegative Poisson intensity and independent closed-neighborhood bits of common
activity `x ∈ [0,1]`, the annealed update is one minus a finite lower tail. The outer index
counts active local bits (including the center), and the inner index counts active extras.
The empty range for `k ≤ i` contributes zero. -/
theorem step_eq_finite (r : ℝ≥0) (k : ℕ) (x : I) :
    step r k x = 1 - ∑ i ∈ range 6, ((5 : ℕ).choose i * (x : ℝ) ^ i * (1 - x) ^ (5 - i)) *
      ∑ j ∈ range (k - i), Real.exp (-(r * (x : ℝ))) * (r * (x : ℝ)) ^ j / j.factorial := by
  let b : ℕ → ℝ := fun i => (5 : ℕ).choose i * (x : ℝ) ^ i * (1 - x) ^ (5 - i)
  have hsum : ∑ i ∈ range 6, b i = 1 := by
    have he : Finset.Icc 0 5 = range 6 := by decide
    simpa only [b, binomTail, he] using binomTail_zero 5 (x : ℝ)
  unfold step
  simp_rw [separate_five]
  change (∫ n, ∑ i ∈ range 6, b i * binomTail n (k - i) x ∂poissonMeasure r) = _
  rw [integral_finsetSum (f := fun i n => b i * binomTail n (k - i) x) _ fun i _ =>
    (conditional_integrable r 0 (k - i) x).const_mul (b i)]
  simp_rw [integral_const_mul, extra_tail, poissonMeasure_real_singleton, NNReal.coe_mul,
    unitInterval.coe_toNNReal, mul_comm (x : ℝ) (r : ℝ), mul_sub, mul_one]
  rw [sum_sub_distrib, hsum]

/-- Threshold zero activates regardless of the input activity, including zero. -/
theorem step_zero (r : ℝ≥0) (x : ℝ) : step r 0 x = 1 := by simp [step, binomTail_zero]

/-- At threshold one and `x ∈ [0,1]`, failure means all five local bits and all active
Poisson extras are absent, for every nonnegative intensity `r`. -/
theorem step_one (r : ℝ≥0) (x : I) :
    step r 1 x = 1 - (1 - x.val) ^ 5 * Real.exp (-(r * x.val)) := by
  rw [step_eq_finite]
  norm_num [sum_range_succ]

/-- At zero intensity the Poisson degree is zero and only the five closed-neighborhood bits
remain. For activity in `[0,1]` this is the binomial upper-tail probability. -/
theorem step_rate_zero (k : ℕ) (x : ℝ) : step 0 k x = binomTail 5 k x := by
  have h : poissonMeasure 0 = Measure.dirac 0 := by
    apply Measure.ext_of_singleton
    intro n
    cases n <;> simp [poissonMeasure_singleton]
  simp [step, h]

/-- For any nonnegative intensity, zero activity cannot meet a positive threshold. -/
theorem step_at_zero (r : ℝ≥0) {k : ℕ} (hk : 0 < k) : step r k 0 = 0 := by
  simp [step, binomTail_zero_right hk]

/-- At full activity and nonnegative intensity the five local bits alone meet any threshold
up to five, even when there are no long edges. -/
theorem step_at_one (r : ℝ≥0) {k : ℕ} (hk : k ≤ 5) : step r k 1 = 1 := by
  simp [step, fun n => binomTail_one_right (show k ≤ n + 5 by omega)]

-- After the constant and linear terms are removed, the defect divided by ε is still a
-- polynomial times an exponential. Keep the polynomial in powers of local failures.
private noncomputable def remainder (r e : ℝ) : ℝ :=
  let a := 1 - e
  let z := r * a
  e ^ 2 * (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24) +
    5 * a * e * (1 + z + z ^ 2 / 2 + z ^ 3 / 6) +
    10 * a ^ 2 * (1 + z + z ^ 2 / 2) +
    10 * ((-3 + 3 * e - e ^ 2) + r * (-4 + 6 * e - 4 * e ^ 2 + e ^ 3)) +
    5 * (6 - 4 * e + e ^ 2)

private noncomputable def factor (r e : ℝ) : ℝ :=
  Real.exp (-r) * Real.exp (r * e) * (5 + (10 * r - 10) * e + e ^ 2 * remainder r e)

private theorem defect (r : ℝ≥0) {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1) :
    1 - step r 5 (1 - e) = e * factor r e := by
  let x : I := ⟨1 - e, by constructor <;> linarith [he.1, he.2]⟩
  rw [step_eq_finite r 5 x]
  simp only [x, sub_sub_cancel, factor, remainder]
  norm_num [sum_range_succ, Nat.choose, Nat.factorial]
  rw [show -((r : ℝ) * (1 - e)) = -(r : ℝ) + (r : ℝ) * e by ring, Real.exp_add]
  ring

private theorem factor_zero (r : ℝ) : factor r 0 = 5 * Real.exp (-r) := by simp [factor, mul_comm]

private theorem continuous_factor (r : ℝ) : Continuous (factor r) := by
  unfold factor remainder
  fun_prop

/-- For `ε > 0`, some `δ ∈ (0,1]` keeps `factor r e` within `ε` of `factor r 0` for `e ∈ [0,δ]`. -/
private theorem exists_factor_close (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ e ∈ Icc (0 : ℝ) δ, dist (factor r e) (factor r 0) < ε := by
  obtain ⟨η, hη, h⟩ := Metric.continuous_iff.mp (continuous_factor r) 0 ε hε
  refine ⟨min 1 (η / 2), ⟨lt_min zero_lt_one (by positivity), min_le_left _ _⟩, fun e he => h e ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg he.1]
  linarith [he.2.trans (min_le_right 1 (η / 2))]

/-- At threshold five with nonnegative Poisson intensity, the activity derivative at one, taken
from inside `[0,1]`, is five times the probability of sampling no extra neighbors. -/
theorem hasDerivWithinAt_step_five (r : ℝ≥0) :
    HasDerivWithinAt (step r 5) (5 * Real.exp (-r)) (Icc 0 1) 1 := by
  let g := fun x : ℝ => factor r (1 - x)
  have hg : DifferentiableAt ℝ g 1 := by unfold g factor remainder; fun_prop
  have hd := (((hasDerivAt_id (1 : ℝ)).const_sub 1).mul hg.hasDerivAt).const_sub 1
  have h : HasDerivAt (fun x : ℝ => 1 - (1 - x) * g x) (5 * Real.exp (-r)) 1 := by
    simpa [g, factor_zero] using hd
  apply h.hasDerivWithinAt.congr_of_mem _ (by simp)
  intro x hx
  have he := defect r (e := 1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [sub_sub_cancel] at he
  dsimp [g]
  linarith

private theorem factor_deriv (r : ℝ) :
    HasDerivAt (factor r) (Real.exp (-r) * (15 * r - 10)) 0 := by
  have hr : DifferentiableAt ℝ (remainder r) 0 := by unfold remainder; fun_prop
  have e := (hasDerivAt_id (0 : ℝ)).const_mul r
  have p := (((hasDerivAt_id (0 : ℝ)).const_mul (10 * r - 10)).const_add 5).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul hr.hasDerivAt)
  have h := (e.exp.const_mul (Real.exp (-r))).mul p
  convert h using 1
  · rfl
  · simp
    ring

/-- At threshold five and intensity `r = log 5`, the next annealed inactive fraction for activity
`1 - ε` has linear coefficient one and quadratic coefficient `3 log 5 - 2`. The error is bounded
by a constant times `ε³` uniformly on `0 ≤ ε ≤ 1`. -/
theorem critical_defect_bound (r : ℝ≥0) (hr : (r : ℝ) = Real.log 5) :
    ∃ C > (0 : ℝ), ∀ e ∈ Icc (0 : ℝ) 1,
      |1 - step r 5 (1 - e) - e - (3 * Real.log 5 - 2) * e ^ 2| ≤ C * e ^ 3 := by
  have hf : ContDiffOn ℝ (1 + 1 : ℕ) (factor r) (Icc (0 : ℝ) 1) := by
    unfold factor remainder
    fun_prop
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := 1) hf
  have he : Real.exp (-(r : ℝ)) = 1 / 5 := by
    rw [hr, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hD := (factor_deriv r).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 0 (by simp))
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun e h => ?_⟩
  have ht := hC e h
  rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one, hD,
    factor_zero, he] at ht
  norm_num [Real.norm_eq_abs, smul_eq_mul] at ht
  rw [defect r h]
  have ha : e * factor r e - e - (3 * Real.log 5 - 2) * e ^ 2 =
      e * (factor r e - (5 * (1 / 5) + e * (1 / 5 * (15 * r - 10)))) := by rw [hr]; ring
  rw [ha, abs_mul, abs_of_nonneg h.1]
  calc
    _ ≤ e * (C * e ^ 2) := mul_le_mul_of_nonneg_left (by convert ht using 1; ring_nf) h.1
    _ = C * e ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg h.1 _)

private theorem critical_coeff_pos : 0 < 3 * Real.log 5 - 2 := by
  have h : 1 < Real.log 5 := (Real.lt_log_iff_exp_lt (by norm_num)).2
    (Real.exp_one_lt_three.trans (by norm_num))
  linarith

/-- For threshold five at intensity `r = log 5`, a sufficiently small positive inactive fraction
grows by at least half its positive quadratic term in one annealed step. Full activity remains
fixed; the strict repulsion is from below. -/
theorem critical_growth (r : ℝ≥0) (hr : (r : ℝ) = Real.log 5) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ e ∈ Ioc (0 : ℝ) δ,
      e + (3 * Real.log 5 - 2) / 2 * e ^ 2 ≤ 1 - step r 5 (1 - e) := by
  obtain ⟨C, hC, hb⟩ := critical_defect_bound r hr
  let a := 3 * Real.log 5 - 2
  have ha : 0 < a := critical_coeff_pos
  refine ⟨min 1 (a / (2 * C)), ⟨lt_min zero_lt_one (div_pos ha (by positivity)),
    min_le_left _ _⟩, fun e he => ?_⟩
  have h1 := he.2.trans (min_le_left _ _)
  have h2 := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp (he.2.trans (min_le_right _ _))
  have h3 := (abs_le.mp (hb e ⟨he.1.le, h1⟩)).1
  dsimp [a] at h2
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg e)]

/-- At Poisson intensity above `log 5`, every deterministic threshold-five orbit starting close to
full activity from below converges to one. This is an iteration of the annealed update, not
an assertion about random trajectories on a finite graph. -/
theorem attracts_above (r : ℝ≥0) (hr : Real.log 5 < r) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc (1 - δ) 1,
      Tendsto (fun n : ℕ => (step r 5)^[n] x) atTop (𝓝 1) := by
  have hS : factor r 0 < 1 := by
    rw [factor_zero, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 5)] using Real.exp_lt_exp.mpr hr
  let q := (1 + factor r 0) / 2
  have hq : 0 ≤ q := by dsimp [q]; rw [factor_zero]; positivity
  have hq' : q < 1 := by dsimp [q]; linarith
  obtain ⟨δ, hδ, h⟩ := exists_factor_close r (ε := q - factor r 0) (by dsimp [q]; linarith)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  let d := fun n : ℕ => 1 - (step r 5)^[n] x
  have h0 : d 0 ∈ Icc 0 δ := ⟨by simpa [d] using sub_nonneg.mpr hx.2, by
    simp only [d, Function.iterate_zero_apply]; linarith [hx.1]⟩
  have hs (n : ℕ) (hn : d n ∈ Icc 0 δ) : 0 ≤ d (n + 1) ∧ d (n + 1) ≤ q * d n := by
    have he : d n ∈ Icc (0 : ℝ) 1 := ⟨hn.1, hn.2.trans hδ.2⟩
    have hf : factor r (d n) < q := by linarith [(abs_lt.mp (h (d n) hn)).2]
    have hd : d (n + 1) = 1 - step r 5 (1 - d n) := by simp [d, Function.iterate_succ_apply']
    rw [hd]
    refine ⟨sub_nonneg.mpr (step_mem r 5 ⟨1 - d n, by constructor <;> linarith [he.1, he.2]⟩).2,
      ?_⟩
    rw [defect r he, mul_comm]
    exact mul_le_mul_of_nonneg_right hf.le hn.1
  have hb (n : ℕ) : d n ∈ Icc 0 δ ∧ d n ≤ q ^ n * d 0 := by
    induction n with
    | zero => exact ⟨h0, by simp⟩
    | succ n ih =>
      have z := hs n ih.1
      refine ⟨⟨z.1, z.2.trans ((mul_le_of_le_one_left ih.1.1 hq'.le).trans ih.1.2)⟩, ?_⟩
      rw [pow_succ']
      exact z.2.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left ih.2 hq)
  have ht : Tendsto d atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const (d 0))
    (.of_forall fun n => (hb n).1.1) (.of_forall fun n => (hb n).2)
  simpa [d] using (tendsto_const_nhds (x := (1 : ℝ))).sub ht

private theorem quadratic_growth (r : ℝ≥0) (hr : (r : ℝ) ≤ Real.log 5) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ c > (0 : ℝ), ∀ e ∈ Ioc (0 : ℝ) δ,
      e + c * e ^ 2 ≤ 1 - step r 5 (1 - e) := by
  rcases lt_or_eq_of_le hr with hlt | heq
  · have hS : 1 < factor r 0 := by
      rw [factor_zero, Real.exp_neg, ← div_eq_mul_inv, one_lt_div (Real.exp_pos _)]
      simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 5)] using Real.exp_lt_exp.mpr hlt
    let c := (factor r 0 - 1) / 2
    have hc : 0 < c := by dsimp [c]; linarith
    obtain ⟨δ, hδ, h⟩ := exists_factor_close r (ε := factor r 0 - (1 + c)) (by dsimp [c]; linarith)
    refine ⟨δ, hδ, c, hc, fun e he => ?_⟩
    have hu := he.2.trans hδ.2
    have hl : 1 + c < factor r e := by linarith [(abs_lt.mp (h e (Ioc_subset_Icc_self he))).1]
    rw [defect r ⟨he.1.le, hu⟩]
    nlinarith [mul_nonneg he.1.le (sub_nonneg.mpr hl.le),
      mul_nonneg (mul_nonneg hc.le he.1.le) (sub_nonneg.mpr hu)]
  · obtain ⟨δ, hδ, h⟩ := critical_growth r heq
    exact ⟨δ, hδ, _, half_pos critical_coeff_pos, h⟩

/-- At nonnegative intensity at or below `log 5`, a sufficiently close but not fully active
starting state exits a fixed left neighborhood of one after finitely many deterministic
threshold-five steps. Equality is included; at full activity the map instead stays fixed. -/
theorem repels_at_or_below (r : ℝ≥0) (hr : (r : ℝ) ≤ Real.log 5) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Ico (1 - δ) 1, ∃ n : ℕ, (step r 5)^[n] x < 1 - δ := by
  obtain ⟨δ, hδ, c, hc, h⟩ := quadratic_growth r hr
  refine ⟨δ, hδ, fun x hx => ?_⟩
  by_contra! hn
  let d := fun n : ℕ => 1 - (step r 5)^[n] x
  have h0 : 0 < d 0 := by simpa [d] using hx.2
  have hu (n : ℕ) : d n ≤ δ := by dsimp [d]; linarith [hn n]
  have hrec (n : ℕ) (hp : 0 < d n) : d n + c * (d n) ^ 2 ≤ d (n + 1) := by
    have hg := h (d n) ⟨hp, hu n⟩
    simpa [d, Function.iterate_succ_apply'] using hg
  have hb (n : ℕ) : d 0 ≤ d n ∧ d 0 + n * (c * d 0 ^ 2) ≤ d n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hp := h0.trans_le ih.1
      have hg := hrec n hp
      have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le ih.1 2) hc.le
      push_cast
      constructor <;> nlinarith [ih.1, ih.2, mul_nonneg hc.le (sq_nonneg (d n))]
  obtain ⟨n, hN⟩ := exists_nat_gt (δ / (c * (d 0) ^ 2))
  have hm := (div_lt_iff₀ (by positivity : 0 < c * (d 0) ^ 2)).mp hN
  linarith [(hb n).2, hu n]

end Domains.Biology.Neuroscience.NeuropercolationMeanField
