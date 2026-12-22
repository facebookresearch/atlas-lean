/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Renewal.ElementaryRate
public import MathlibExt.Probability.Distributions.ExponentialMoments
public import MathlibExt.Probability.Statistics.Slutsky
public import Mathlib.Probability.Distributions.Geometric
import MathlibExt.Probability.Process.ThinningMean
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rényi’s exponential limit for rare retained renewals

A single exponential clock gives a geometric count for each positive retention probability.
When the probability vanishes, the positive count times that probability converges to the
clock. A strong law for the epochs then controls the random average: outside one small
exceptional set, all sufficiently late averages are close to the mean. The index need not
be independent of the epochs for this step.

For independent marks the first true index has exactly the geometric failure law. Adding
one converts that index to a renewal epoch. The finite-probability mixture identities need
independence from the epochs or count; the exponential limit does not. No second moment is
used. A. Rényi (1956) is credited for the classical independent rarefaction theorem; the
coupling, transfer and dependent-mark formulation here are proved directly. For conventions
on independent geometric clocks see D. A. Levin and Y. Peres, with contributions by E. L.
Wilmer, *Markov Chains and Mixing Times*, 2nd ed., §24.1, p. 335.
-/

noncomputable section
namespace ProbabilityTheory.RareRenewal
open MeasureTheory Filter Real Finset
open scoped ENNReal NNReal Topology Function _root_.unitInterval

private instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

private lemma geometric_cdf {p : I} (hp : 0 < (p : ℝ)) (k : ℕ) :
    (geometricMeasure p).real (Set.Iio k) = 1 - (1 - (p : ℝ)) ^ k := by
  have pn : p ≠ 0 := fun h ↦ by subst p; exact lt_irrefl _ hp
  rw [← Finset.coe_range, ← sum_measureReal_singleton]; simp_rw [geometricMeasure_real_singleton pn]
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, pow_succ]; ring

private lemma exp_cdf (x : ℝ) (hx : 0 ≤ x) : (expMeasure 1).real (Set.Iic x) = 1 - exp (-x) := by
  change (expMeasure 1).real {y : ℝ | y ≤ x} = 1 - exp (-x)
  simpa only [id_eq, one_mul] using
    (measureReal_le_of_hasLaw_expMeasure one_pos (HasLaw.id (μ := expMeasure 1)) hx)
private lemma exp_pos_ae : ∀ᵐ x ∂expMeasure 1, 0 < x := by
  have z : (expMeasure 1).real (Set.Iic 0) = 0 := by rw [exp_cdf _ le_rfl]; simp
  rw [ae_iff]; change expMeasure 1 {x | ¬ 0 < x} = 0
  rw [show {x : ℝ | ¬ 0 < x} = Set.Iic 0 by ext; simp,
    ← ofReal_measureReal (measure_ne_top _ _), z]; simp

/-- **Geometric clock on exponential space.** For $0<p<1$ set the number of failures to
$\lceil x/[-\log(1-p)]\rceil-1$, using natural subtraction. For $p=1$ return zero.

Source: quantile construction proved here, using the positive-count convention of Levin
and Peres, [§24.1, p. 335](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=351). -/
@[expose] public def clockFailures (p : I) (x : ℝ) : ℕ :=
  if (p : ℝ) = 1 then 0 else ⌈x / (-log (1 - p))⌉₊ - 1
private lemma meas_fails (p : I) : Measurable (clockFailures p) := by
  unfold clockFailures; split_ifs <;> fun_prop
private lemma rate_pos {p : I} (hp : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) : 0 < -log (1 - p) :=
  neg_pos.mpr (log_neg (by linarith) (by linarith))
private lemma ceil_fails {p : I} {x : ℝ} (hp : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) (hx : 0 < x) :
    clockFailures p x + 1 = ⌈x / (-log (1 - p))⌉₊ := by
  have pos : 0 < ⌈x / (-log (1 - p))⌉₊ := Nat.ceil_pos.mpr (div_pos hx (rate_pos hp h1))
  simp [clockFailures, h1.ne, Nat.sub_add_cancel pos]
private lemma fails_law {p : I} (hp : 0 < (p : ℝ)) :
    HasLaw (clockFailures p) (geometricMeasure p) (expMeasure 1) := by
  refine ⟨(meas_fails p).aemeasurable, ?_⟩; let ν := (expMeasure 1).map (clockFailures p)
  have cdf (k : ℕ) : ν.real (Set.Iio k) = (geometricMeasure p).real (Set.Iio k) := by
    rw [geometric_cdf hp,
      show ν.real (Set.Iio k) = (expMeasure 1).real ((clockFailures p) ⁻¹' Set.Iio k)
        by
          dsimp only [ν]; rw [measureReal_def, Measure.map_apply (meas_fails p) measurableSet_Iio]
          rfl]
    rcases eq_or_lt_of_le p.2.2 with one|less
    · cases k with
      | zero => simp
      | succ k =>
        rw [show clockFailures p ⁻¹' Set.Iio (k + 1) = Set.univ by ext; simp [clockFailures, one]]
        simp [one]
    · have eq : (clockFailures p ⁻¹' Set.Iio k) =ᵐ[expMeasure 1] Set.Iic (k * (-log (1 - p))) := by
        filter_upwards [exp_pos_ae] with x hx
        change (clockFailures p x < k) ↔ (x ≤ (k : ℝ) * (-log (1 - p)))
        rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, ceil_fails hp less hx, Nat.ceil_le,
          div_le_iff₀ (rate_pos hp less)]
      rw [measureReal_congr eq, exp_cdf _ (mul_nonneg (Nat.cast_nonneg _) (rate_pos hp less).le)]
      rw [show - ((k : ℝ)* -log (1 - p)) = k * log (1 - p) by ring,
        exp_nat_mul, exp_log (by linarith)]
  change ν = _; apply Measure.ext_of_singleton; intro k
  have single : ({k} : Set ℕ) = Set.Iio (k + 1) \ Set.Iio k := by
    ext i; simp only [Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Iio]; omega
  have sub : Set.Iio k ⊆ Set.Iio (k + 1) := Set.Iio_subset_Iio k.le_succ
  have rr : ν.real {k} = (geometricMeasure p).real {k} := by
    rw [single, measureReal_sdiff sub measurableSet_Iio (measure_ne_top _ _),
      measureReal_sdiff sub measurableSet_Iio (measure_ne_top _ _), cdf, cdf]
  exact (ofReal_measureReal (measure_ne_top ν _)).symm.trans
    ((congrArg ENNReal.ofReal rr).trans (ofReal_measureReal (measure_ne_top _ _)))

private lemma clock_bounds {p : I} (hp : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) {x : ℝ} (hx : 0 < x) :
    (1 - (p : ℝ)) * x ≤ (p : ℝ) * (clockFailures p x + 1 : ℕ) ∧
      (p : ℝ) * (clockFailures p x + 1 : ℕ) ≤ x + p := by
  let r := -log (1 - p); have rp : 0 < r := rate_pos hp h1
  have rate₁ : (p : ℝ) ≤ r := by
    dsimp [r]; linarith [log_le_sub_one_of_pos (show 0 < 1 - (p : ℝ) by linarith)]
  have rate₂ : (1 - (p : ℝ)) * r ≤ p := by
    have t := one_sub_inv_le_log_of_pos (show 0 < 1 - (p : ℝ) by linarith)
    field_simp at t; dsimp [r]; linarith
  rw [ceil_fails hp h1 hx]; change _ ≤ (p : ℝ) * (⌈x / r⌉₊ : ℕ) ∧ _
  have lo := Nat.le_ceil (x / r); have hi : (⌈x / r⌉₊:ℝ) ≤ x / r + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hx.le rp.le)).le
  constructor
  · calc
      _ = (1 - (p : ℝ)) * r * (x / r) := by field_simp
      _ ≤ (p : ℝ) * (x / r) := mul_le_mul_of_nonneg_right rate₂ (div_nonneg hx.le rp.le)
      _ ≤ _ := mul_le_mul_of_nonneg_left lo hp.le
  · apply (mul_le_mul_of_nonneg_left hi hp.le).trans
    rw [mul_add, mul_one, ← mul_div_assoc]
    apply add_le_add _ le_rfl; rw [div_le_iff₀ rp]
    nlinarith [mul_le_mul_of_nonneg_right rate₁ hx.le]

/-- **Realization and rounding error of the geometric clock.** For $0<p\le1$, under
$\mathrm{Exp}(1)$
the failure count has the failures-before-success geometric law, including immediate
success for $p=1$. For each positive clock reading $x$, the rescaled positive count
is between $(1-p)x$ and $x+p$. The same clock thus realizes all positive retention probabilities.

Source: exact coupling proved here by matching exponential and geometric survival
functions. Levin and Peres,
[§24.1, p. 335](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=351),
use the positive-count geometric convention; they do not state this error bound. -/
public theorem clock_coupling {p : I} (hp : 0 < (p : ℝ)) :
    HasLaw (clockFailures p) (geometricMeasure p) (expMeasure 1) ∧ ∀ x > (0 : ℝ),
      (1 - (p : ℝ)) * x ≤ (p : ℝ) * (clockFailures p x + 1 : ℕ) ∧
        (p : ℝ) * (clockFailures p x + 1 : ℕ) ≤ x + p := by
  refine ⟨fails_law hp, fun x hx ↦ ?_⟩; rcases eq_or_lt_of_le p.2.2 with eq|less
  · simp [clockFailures, eq, hx.le]
  · exact clock_bounds hp less hx

/-- **A rare geometric count has an exponential limit.** If $p_n>0$ tends to zero and
$J_n$ has the geometric law counting failures before the first success, then $p_n(J_n+1)$
converges in distribution to an exponential of rate one. The $J_n$ need not be mutually
independent. The success is included in the scaled count.

Source: elementary clock limit proved here for A. Rényi's theorem (1956). For the
positive-count convention see D. A. Levin and Y. Peres, with contributions by E. L. Wilmer,
*Markov Chains and Mixing Times*, 2nd ed.,
[§24.1, p. 335](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=351). -/
public theorem geometric_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (p : ℕ → I) (hp : ∀ n, 0 < (p n : ℝ)) (lim : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0))
    (J : ℕ → Ω → ℕ) (law : ∀ n, HasLaw (J n) (geometricMeasure (p n)) μ) :
    letI := isProbabilityMeasure_expMeasure (r := 1) one_pos
    TendstoInDistribution (fun n w ↦ (p n : ℝ) * (J n w + 1 : ℕ))
      atTop id (fun _ ↦ μ) (expMeasure 1) := by
  let B n (x : ℝ) := (p n : ℝ) * (clockFailures (p n) x + 1 : ℕ)
  have model : TendstoInDistribution B atTop id (fun _ ↦ expMeasure 1) (expMeasure 1) := by
    apply tendstoInDistribution_of_ae_tendsto
      (fun n ↦ (measurable_of_countable (fun j : ℕ ↦ (p n : ℝ) * (j + 1 : ℕ))).comp
        (meas_fails _) |>.aemeasurable) aemeasurable_id
    filter_upwards [exp_pos_ae] with x hx
    have both := (lim.eventually_lt_const (by norm_num : (0 : ℝ) < 1)).mono
      (fun n hn ↦ clock_bounds (hp n) hn hx)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := fun n ↦ B n x)
      (g := fun n ↦ (1 - (p n : ℝ)) * x) (h := fun n ↦ x + (p n : ℝ)) _ _
      (both.mono fun _ h ↦ h.1) (both.mono fun _ h ↦ h.2)
    · simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub lim).mul_const x
    · simpa using (tendsto_const_nhds (x := x)).add lim
  have f (n : ℕ) : Measurable (fun j : ℕ ↦ (p n : ℝ) * (j + 1 : ℕ)) := measurable_of_countable _
  exact model.congr_map (fun n ↦ (f n).comp_aemeasurable (law n).aemeasurable)
    (fun n ↦ (((hasLaw_map (f n).aemeasurable).comp (law n)).map_eq.trans
      ((hasLaw_map (f n).aemeasurable).comp (fails_law (hp n))).map_eq.symm))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Finite-retention law under independence.** If $J$ is the failures-before-success
count with success probability $p>0$, independent of each measurable epoch $S_{k+1}$, then for
each measurable set $A$ the probability of $S_{J+1}\in A$ is the
mixture of the epoch probabilities with weights $(1-p)^kp$. No independence among the
epochs themselves is assumed. Unlike the limit theorem, this exact law does require
control of the dependence between the index and the summands.

Source: conditioning on the index, proved here. Compare the independent geometric-time
average in Levin and Peres,
[§24.1, p. 335](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=351);
the epoch and event in this statement are general. -/
public theorem independent_mixture {p : I} (hp : 0 < (p : ℝ)) (J : Ω → ℕ) (mj : Measurable J)
    (law : HasLaw J (geometricMeasure p) μ) (S : ℕ → Ω → ℝ) (ms : ∀ k, Measurable (S k))
    (ind : ∀ k, IndepFun J (S (k + 1)) μ) {A : Set ℝ} (ma : MeasurableSet A) :
    μ.real {w | S (J w + 1) w ∈ A} =
      ∑' k : ℕ, (1 - (p : ℝ)) ^ k * (p : ℝ) * μ.real (S (k + 1) ⁻¹' A) := by
  let E (k : ℕ) := J ⁻¹' {k} ∩ S (k + 1) ⁻¹' A
  have eq : {w | S (J w + 1) w ∈ A} = ⋃ k, E k := by
    ext w; constructor
    · intro hw; exact Set.mem_iUnion.mpr ⟨J w, rfl, hw⟩
    · intro hw; obtain ⟨k, hk, hA⟩ := Set.mem_iUnion.mp hw; change J w = k at hk
      change S (J w + 1) w ∈ A; rw [hk]; exact hA
  have dis : Pairwise (Disjoint on E) := by
    intro i j ne; apply Set.disjoint_left.mpr; intro w wi wj
    exact ne ((show J w = i from wi.1).symm.trans (show J w = j from wj.1))
  rw [eq, measureReal_def,
    measure_iUnion dis (fun k ↦ (mj (measurableSet_singleton k)).inter (ms _ ma)),
    ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top _ _)]
  apply tsum_congr; intro k
  rw [(ind k).measure_inter_preimage_eq_mul {k} A (measurableSet_singleton _) ma,
    ENNReal.toReal_mul]
  have jlaw : μ.real (J ⁻¹' {k}) = (geometricMeasure p).real {k} :=
    law.measureReal_eq (p := fun j ↦ j = k) (measurableSet_singleton k)
  have pn : p ≠ 0 := by intro eq; subst p; exact lt_irrefl _ hp
  rw [geometricMeasure_real_singleton pn] at jlaw
  exact congrArg (· * μ.real (S (k + 1) ⁻¹' A)) jlaw

private lemma random_average (A : ℕ → Ω → ℝ) (m : ℝ) (ms : ∀ k, Measurable (A k))
    (ae : ∀ᵐ w ∂μ, Tendsto (fun k ↦ A k w) atTop (𝓝 m)) (J : ℕ → Ω → ℕ)
    (esc : ∀ K : ℕ, Tendsto (fun n ↦ μ.real {w | J n w < K}) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n w ↦ A (J n w + 1) w) atTop (fun _ ↦ m) := by
  rw [tendstoInMeasure_iff_measureReal_dist]; intro ε epos
  apply tendsto_order.mpr; constructor
  · intro b hb; exact Eventually.of_forall (fun _ ↦ hb.trans_le measureReal_nonneg)
  · intro b hb
    obtain ⟨s, _, small, unif⟩ := tendstoUniformlyOn_of_ae_tendsto' (g := fun _ ↦ m)
      (fun k ↦ (ms k).aestronglyMeasurable) ae (ENNReal.ofReal_pos.mpr (half_pos hb))
    have sb : μ.real s ≤ b / 2 := ENNReal.toReal_le_of_le_ofReal (half_pos hb).le small
    obtain ⟨K, hK⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp unif) ε epos)
    filter_upwards [(esc K).eventually_lt_const (half_pos hb)] with n hn
    have sub : {w | ε ≤ dist (A (J n w + 1) w) m} ⊆ s ∪ {w | J n w < K} := by
      intro w hw; by_cases sw : w ∈ s
      · exact Or.inl sw
      · right; change J n w < K; by_contra! bad; have h := hK (J n w + 1) (by omega) w sw
        change ε ≤ dist (A (J n w + 1) w) m at hw
        exact (not_lt.mpr hw) ((dist_comm m (A (J n w + 1) w)) ▸ h)
    exact (measureReal_mono sub (measure_ne_top _ _)).trans_lt
      ((measureReal_union_le ..).trans_lt (by linarith only [sb, hn]))

omit [IsProbabilityMeasure μ] in
private lemma measurable_random (A : ℕ → Ω → ℝ) (ms : ∀ k, Measurable (A k)) (J : Ω → ℕ)
    (mj : AEMeasurable J μ) :
    AEMeasurable (fun w ↦ A (J w + 1) w) μ := by
  let f (z : ℕ × Ω) := A (z.1 + 1) z.2
  have mf : Measurable f := measurable_from_prod_countable_right (fun n ↦ ms (n + 1))
  exact mf.comp_aemeasurable (mj.prodMk aemeasurable_id)

/-- **Rényi's geometric-sum limit.** If the sample averages $S_k/k$ converge almost
surely to a positive finite $m$, and the number of summands is geometric on
$\{1,2,\ldots\}$ with success probability $p_n\to0$, then $p_n S_{N_n}/m$ converges in
distribution to the rate-one exponential law. Only the index marginals are required: the
indices may depend on the summands or on each other. The epochs may be signed.

Source: A. Rényi (1956), classical independent geometric-sum limit. The strong-law
form, including its coupling extension, is proved here using uniform convergence off
small exceptional sets and the geometric clock limit above. -/
public theorem geometric_sum_limit (S : ℕ → Ω → ℝ) (ms : ∀ k, Measurable (S k)) {m : ℝ} (hm : 0 < m)
    (slln : ∀ᵐ w ∂μ, Tendsto (fun k : ℕ ↦ S k w / k) atTop (𝓝 m))
    (p : ℕ → I) (hp : ∀ n, 0 < (p n : ℝ)) (lim : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0))
    (J : ℕ → Ω → ℕ) (law : ∀ n, HasLaw (J n) (geometricMeasure (p n)) μ) :
    letI := isProbabilityMeasure_expMeasure (r := 1) one_pos
    TendstoInDistribution (fun n w ↦ (p n : ℝ) * S (J n w + 1) w / m)
      atTop id (fun _ ↦ μ) (expMeasure 1) := by
  let A (k : ℕ) (w : Ω) := (S k w / k) / m
  have ma k : Measurable (A k) := ((ms k).div_const _).div_const _
  have avg : ∀ᵐ w ∂μ, Tendsto (fun k ↦ A k w) atTop (𝓝 1) := by
    filter_upwards [slln] with w hw; simpa [A, hm.ne'] using hw.div_const m
  have esc K : Tendsto (fun n ↦ μ.real {w | J n w < K}) atTop (𝓝 0) := by
    have e n : μ.real {w | J n w < K} = 1 - (1 - (p n : ℝ)) ^ K :=
      (law n).measureReal_eq (p := fun j ↦ j < K) (Set.toFinite _).measurableSet
        |>.trans (geometric_cdf (hp n) K)
    simp_rw [e]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((tendsto_const_nhds (x := (1 : ℝ))).sub lim).pow K)
  have r := (geometric_limit p hp lim J law).mul_of_tendstoInMeasure_const
    (random_average A 1 ma avg J esc) (fun n ↦ measurable_random A ma _ (law n).aemeasurable)
  apply r.congr (fun n ↦ ae_of_all _ fun w ↦ ?_) (ae_of_all _ fun _ ↦ one_mul _)
  dsimp [A]; push_cast; field_simp

/-- **Waiting for the first retained renewal.** Let the i.i.d. nonnegative gaps have
finite positive mean $m$. If $J_n$ counts rejected renewals before the first retention
and $J_n$ has the geometric failure law with success probability $p_n>0$ tending to zero,
then $(p_n/m)S_{J_n+1}$ converges in distribution to $\mathrm{Exp}(1)$,
without a variance or strict positivity assumption on the gaps.

Source: renewal formulation of A. Rényi's 1956 rarefaction theorem, proved here from
the strong law. The independent-mark construction is identified below. -/
public theorem renewal_limit (R : RenewalProcess μ) (finite : R.IsPositiveRecurrent)
    (p : ℕ → I) (hp : ∀ n, 0 < (p n : ℝ)) (lim : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0))
    (J : ℕ → Ω → ℕ) (law : ∀ n, HasLaw (J n) (geometricMeasure (p n)) μ) :
    letI := isProbabilityMeasure_expMeasure (r := 1) one_pos
    TendstoInDistribution (fun n w ↦ (p n : ℝ) *
      PoissonProcess.arrivalTime R.gap (J n w + 1) w / R.meanGap.toReal)
      atTop id (fun _ ↦ μ) (expMeasure 1) := by
  have gi := R.isPositiveRecurrent_iff_integrable.mp finite
  have e : R.meanGap.toReal = ∫ w, R.gap 0 w ∂μ := by
    rw [R.meanGap_eq_of_integrable gi, ENNReal.toReal_ofReal (integral_nonneg (R.gap_nonneg 0))]
  have mt : R.meanGap ≠ ⊤ := by rw [R.meanGap_eq_of_integrable gi]; exact ENNReal.ofReal_ne_top
  apply geometric_sum_limit _ _ (ENNReal.toReal_pos R.meanGap_pos.ne' mt) _ p hp lim J law
  · intro k; exact Finset.measurable_fun_sum _ (fun i _ ↦ R.measurable_gap i)
  · rw [e]
    exact strong_law_ae_real R.gap gi (fun i j hij ↦ R.indep_gap.indepFun hij) R.identDistrib_gap

/-- **Number of failures before the first retained renewal.** The mark with index zero
belongs to the first renewal. Use zero as a default if every mark is false; this case
has probability zero for independent marks with common positive retention probability.

Source: geometric first-success convention, as in Levin and Peres,
[§2.2, proof of Proposition 2.3, p. 23](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=39);
the count here is the waiting index minus one. -/
@[expose] public def failures (B : ℕ → Ω → Bool) (w : Ω) : ℕ := by
  classical exact if h : ∃ i, B i w = true then Nat.find h else 0
private def noMark (B : ℕ → Ω → Bool) (k : ℕ) : Set Ω := {w | ∀ i < k, B i w = false}
omit [MeasurableSpace Ω] in
private lemma noMark_eq (B : ℕ → Ω → Bool) (k : ℕ) :
    noMark B k = ⋂ i ∈ range k, B i ⁻¹' {false} := by
  ext; simp [noMark]
private lemma measurable_noMark {B : ℕ → Ω → Bool} (bm : ∀ i, Measurable (B i)) (k : ℕ) :
    MeasurableSet (noMark B k) := by
  rw [noMark_eq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ bm i (measurableSet_singleton _)
omit [MeasurableSpace Ω] in
private lemma spec {B : ℕ → Ω → Bool} {w : Ω} (h : ∃ i, B i w = true) :
    B (failures B w) w = true ∧ ∀ i < failures B w, B i w = false := by
  classical rw [failures, dite_eq_left h]
  exact ⟨Nat.find_spec h, fun i lt ↦ by simpa using Nat.find_min h lt⟩
private lemma meas_failure {B : ℕ → Ω → Bool} (bm : ∀ i, Measurable (B i)) :
    Measurable (failures B) := by
  classical
  have meas (n) : MeasurableSet (B n ⁻¹' {true}) := bm n (measurableSet_singleton _)
  let all := ⋃ i, B i ⁻¹' {true}
  have ex (w : Ω) : w ∈ all ↔ ∃ i, B i w = true := by simp [all]
  apply measurable_to_countable'; intro k
  have e : failures B ⁻¹' {k} = (B k ⁻¹' {true} ∩ noMark B k) ∪ (if k = 0 then allᶜ else ∅) := by
    ext w; by_cases h : ∃ i, B i w = true
    · have hx := ex w |>.mpr h
      by_cases k0 : k = 0 <;> simp [failures, h, Nat.find_eq_iff, noMark, hx, k0]
    · have hx := mt (ex w).mp h; have no : ∀ i, B i w = false := by simpa using h
      by_cases k0 : k = 0
      · subst k; simp [failures, no, hx]
      · simp [failures, no, k0, Ne.symm k0]
  rw [e]; exact (meas k |>.inter (measurable_noMark bm k)).union
    (by split_ifs; exacts [(MeasurableSet.iUnion meas).compl, MeasurableSet.empty])

private lemma none_prob {B : ℕ → Ω → Bool} (bm : ∀ i, Measurable (B i)) {p : I}
    (ind : iIndepFun B μ) (prob : ∀ i, μ.real {w | B i w = true} = p) (k : ℕ) :
    μ.real (noMark B k) = (1 - (p : ℝ)) ^ k := by
  have each i : μ.real (B i ⁻¹' {false}) = 1 - (p : ℝ) := by
    rw [show B i ⁻¹' {false} = {w | B i w = true}ᶜ by ext; simp,
      probReal_compl_eq_one_sub (show MeasurableSet {w | B i w = true}
        from bm i (measurableSet_singleton true)), prob]
  rw [noMark_eq, measureReal_def,
    ind.measure_inter_preimage_eq_mul (range k) (fun _ _ ↦ measurableSet_singleton false),
    ENNReal.toReal_prod]
  change (∏ i ∈ range k, μ.real (B i ⁻¹' {false})) = _
  simp [each]

/-- **Independent retention gives a geometric first index.** For independent Bernoulli
marks with common probability $p>0$, a first true mark exists almost surely and the
number of preceding failures has `geometricMeasure p`. Independence from the renewal
times is not needed for this marginal law.

Source: independent trial calculation in Levin and Peres,
[§2.2, proof of Proposition 2.3, p. 23](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=39),
with an infinite sequence and a null default treated here. -/
public theorem first_mark_law (B : ℕ → Ω → Bool) (bm : ∀ i, Measurable (B i)) {p : I}
    (hp : 0 < (p : ℝ)) (ind : iIndepFun B μ) (prob : ∀ i, μ.real {w | B i w = true} = p) :
    (∀ᵐ w ∂μ, ∃ i, B i w = true) ∧ HasLaw (failures B) (geometricMeasure p) μ := by
  have ae : ∀ᵐ w ∂μ, ∃ i, B i w = true := by
    rw [ae_iff]
    suffices μ.real {w | ¬ ∃ i, B i w = true} = 0
      by rw [← ofReal_measureReal (measure_ne_top _ _), this]; simp
    apply le_antisymm _ measureReal_nonneg
    apply ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr p.2.2)
      (by linarith : 1 - (p : ℝ) < 1))
    intro k
    rw [← none_prob bm ind prob]; apply measureReal_mono _ (measure_ne_top _ _)
    intro w hw i _; have h : B i w ≠ true := fun yes ↦ hw ⟨i, yes⟩
    simpa using h
  refine ⟨ae, (meas_failure bm).aemeasurable, Measure.ext_of_singleton (fun k ↦ ?_)⟩
  rw [Measure.map_apply (meas_failure bm) (measurableSet_singleton _)]
  have eq : failures B ⁻¹' {k} =ᵐ[μ] noMark B k \ noMark B (k + 1) := by
    filter_upwards [ae] with w hw
    have s := spec hw
    have before (l : ℕ) : w ∈ noMark B l ↔ l ≤ failures B w := by
      constructor
      · intro h; by_contra! lt; have bad := h _ lt; rw [s.1] at bad; contradiction
      · intro h i hi; exact s.2 i (hi.trans_le h)
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, before]; omega
  have sub : noMark B (k + 1) ⊆ noMark B k := fun w h i hi ↦ h i (by omega)
  rw [measure_congr eq, ← ofReal_measureReal (measure_ne_top μ _),
    measureReal_sdiff sub (measurable_noMark bm _) (measure_ne_top _ _),
    none_prob bm ind prob, none_prob bm ind prob,
    geometricMeasure_singleton (p := p) (show p ≠ 0 by intro e; subst p; exact lt_irrefl _ hp)]
  congr 1; rw [pow_succ]; ring

/-- **The first retained epoch detects a void in the thinned count.** Assume that at least
one mark occurs almost surely. Then almost surely, simultaneously for every $t\ge0$, the
thinned count vanishes exactly when the first marked epoch is strictly after $t$. An epoch
at $t$ counts;
zero-length gaps, including renewals at time zero, are allowed.

Source: proved here from the definitions of the renewal count and Bernoulli thinning in
the renewal interpretation of A. Rényi's theorem (1956). -/
public theorem thinned_void (R : RenewalProcess μ) (B : ℕ → Ω → Bool)
    (succ : ∀ᵐ w ∂μ, ∃ i, B i w = true) :
    ∀ᵐ w ∂μ, ∀ t : ℝ≥0, PoissonProcess.thinning (PoissonProcess.count R.gap) B t w = 0 ↔
      (t : ℝ) < PoissonProcess.arrivalTime R.gap (failures B w + 1) w := by
  filter_upwards [succ, R.ae_tendsto_arrivalTime] with w hw div; intro t
  let N := PoissonProcess.count R.gap t w; let J := failures B w
  have s := spec hw
  have inds : PoissonProcess.thinning (PoissonProcess.count R.gap) B t w = 0 ↔ N ≤ J := by
    change ((range N).filter fun i ↦ B i w).card = 0 ↔ _
    simp only [card_filter_eq_zero_iff, mem_range]; constructor
    · intro h; by_contra! lt; exact h J lt s.1
    · intro le i hi; rw [s.2 i (hi.trans_le le)]; decide
  obtain ⟨k, _, gap⟩ := div.exists_le_lt_succ (a := 0) (x := (t : ℝ))
    (by simp [PoissonProcess.arrivalTime])
  have count : N = k := PoissonProcess.count_of_gap R.gap t w (fun i ↦ R.gap_nonneg i w) k gap
  rw [inds, count]; have mono := PoissonProcess.arrivalTime_mono R.gap w (fun i ↦ R.gap_nonneg i w)
  constructor
  · intro le; exact gap.2.trans_le (mono (Nat.succ_le_succ le))
  · intro lt; by_contra! bad; exact (not_lt.mpr (mono (show J + 1 ≤ k by omega) |>.trans gap.1)) lt

/-- **Exact void probability of an independent thinning.** At a fixed time $t$ let
$N(t)$ be the measurable unmarked arrival count. Suppose the marks are independent
Bernoulli trials of common success probability $p$ and the count is independent of the
whole sequence. Then the probability that no point is kept is $\mathbb E[(1-p)^{N(t)}]$.
This exact
finite-$p$ formula needs independence from the count, not just independence among marks.

Source: conditioning argument proved here. For the independent-trial no-success factor
see Levin and Peres,
[Prop. 2.4, p. 23](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=39). -/
public theorem thinning_void_mass (N : ℝ≥0 → Ω → ℕ) (t : ℝ≥0) (mn : Measurable (N t))
    (B : ℕ → Ω → Bool) (bm : ∀ k, Measurable (B k)) (p : I) (ind : iIndepFun B μ)
    (prob : ∀ k, μ.real {w | B k w = true} = p) (apart : IndepFun (N t) (fun w i ↦ B i w) μ) :
    μ.real {w | PoissonProcess.thinning N B t w = 0} = ∫ w, (1 - (p : ℝ)) ^ (N t w) ∂μ := by
  let D (k : ℕ) := N t ⁻¹' {k} ∩ noMark B k
  have eq : {w | PoissonProcess.thinning N B t w = 0} = ⋃ k, D k := by
    ext w; change ((range (N t w)).filter fun i ↦ B i w).card = 0 ↔ _
    simp only [card_filter_eq_zero_iff, mem_range, Bool.not_eq_true, Set.mem_iUnion]
    constructor
    · intro h; exact ⟨N t w, rfl, h⟩
    · rintro ⟨k, hk, h⟩; change N t w = k at hk; rw [hk]; exact h
  have dis : Pairwise (Disjoint on D) := by
    intro i j ne; exact Set.disjoint_left.mpr fun w hi hj ↦
      ne ((show N t w = i from hi.1).symm.trans (show N t w = j from hj.1))
  let ν := μ.map (N t)
  have val k : (μ (D k)).toReal = ν.real {k}*(1 - (p : ℝ)) ^ k := by
    let C := ⋂ i ∈ range k, (fun z : ℕ → Bool ↦ z i) ⁻¹' {false}
    have mC : MeasurableSet C :=
      MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
        measurable_pi_apply i (measurableSet_singleton _)
    have pre : (fun w i ↦ B i w) ⁻¹' C = noMark B k := by ext; simp [C, noMark]
    have ip := apart.measure_inter_preimage_eq_mul {k} C (measurableSet_singleton _) mC
    rw [pre] at ip
    change (μ ((N t ⁻¹' {k}) ∩ noMark B k)).toReal = _
    rw [ip, ENNReal.toReal_mul, ← none_prob bm ind prob]
    simp only [ν, measureReal_def, Measure.map_apply mn (measurableSet_singleton _)]
  let f (k : ℕ) := (1 - (p : ℝ)) ^ k
  have mf : Measurable f := measurable_of_countable _
  have fi : Integrable f ν := Integrable.of_bound mf.aestronglyMeasurable 1 (ae_of_all _ fun k ↦ by
    dsimp [f]; rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr p.2.2) _)]
    exact pow_le_one₀ (sub_nonneg.mpr p.2.2) (by linarith [p.2.1]) )
  rw [eq, measureReal_def,
    measure_iUnion dis (fun k ↦ (mn (measurableSet_singleton _)).inter
      (measurable_noMark bm k)),
    ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]
  change _ = ∫ w, f (N t w) ∂μ
  rw [← integral_map mn.aemeasurable mf.aestronglyMeasurable, integral_countable fi]
  simp only [val, smul_eq_mul, f]

/-- **Bernoulli rarefaction of renewal epochs.** In row $n$, attach independent
Bernoulli marks of common positive probability $p_n$ to an integrable renewal process.
Then $p_n$ times the first retained epoch divided by the mean gap converges in law to
$\mathrm{Exp}(1)$ when $p_n\to0$. The mark rows need not be independent of each other;
even independence between the marks and the gaps is unnecessary for this limit.

Source: A. Rényi (1956), independent rarefaction of a renewal process. The extension
allowing dependence between marks and gaps is proved here; the gaps remain i.i.d. -/
public theorem thinning_limit (R : RenewalProcess μ) (finite : R.IsPositiveRecurrent)
    (p : ℕ → I) (hp : ∀ n, 0 < (p n : ℝ)) (lim : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0))
    (B : ℕ → ℕ → Ω → Bool) (bm : ∀ n i, Measurable (B n i)) (ind : ∀ n, iIndepFun (B n) μ)
    (prob : ∀ n i, μ.real {w | B n i w = true} = p n) :
    letI := isProbabilityMeasure_expMeasure (r := 1) one_pos
    TendstoInDistribution (fun n w ↦ (p n : ℝ) *
      PoissonProcess.arrivalTime R.gap (failures (B n) w + 1) w / R.meanGap.toReal)
      atTop id (fun _ ↦ μ) (expMeasure 1) :=
  renewal_limit R finite p hp lim _
    (fun n ↦ (first_mark_law (B n) (bm n) (hp n) (ind n) (prob n)).2)

end ProbabilityTheory.RareRenewal
