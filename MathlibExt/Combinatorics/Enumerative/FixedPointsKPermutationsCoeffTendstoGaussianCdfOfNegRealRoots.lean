/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import MathlibExt.Probability.LindebergFeller
import MathlibExt.Probability.BernoulliSumPmf
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Data.List.GetD

/-!
# Central limit theorem for polynomials with nonpositive real zeros

The normalized coefficient distributions of split real polynomials with nonpositive roots
converge to the standard Gaussian distribution when their variances tend to infinity.
The proof identifies the coefficient distributions with sums of independent Bernoulli variables
and applies the Lindeberg–Feller central limit theorem.

Source: Moussa Benoumhani, *The Distribution of the Number of Fixed Points in k-Permutations*,
INTEGERS 24 (2024), Article A54, Theorem 5 (`integers-2024-A54-thm-5`).
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Polynomial Topology MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction

private theorem eventually_eval_one_ne_zero (Q : ℕ → ℝ[X])
    (hvar : Tendsto (fun n =>
      (Q n).derivative.eval 1 / (Q n).eval 1 +
        (Q n).derivative.derivative.eval 1 / (Q n).eval 1 -
        ((Q n).derivative.eval 1 / (Q n).eval 1) ^ 2) atTop atTop) :
    ∀ᶠ n in atTop, (Q n).eval 1 ≠ 0 := by
  filter_upwards [hvar.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  intro h
  simp [h] at hn

private theorem root_parameter (r : ℝ) (hr : r ≤ 0) :
    1 / (1 - r) ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : 1 ≤ 1 - r := by linarith
  constructor
  · positivity
  · exact (div_le_one (by linarith : 0 < 1 - r)).mpr hden

private theorem centered_bernoulli_bound (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (b : Bool) : |(if b then (1 : ℝ) else 0) - p| ≤ 1 := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg,
    abs_of_nonneg hp.1, abs_of_nonneg (sub_nonneg.mpr hp.2)] <;> linarith [hp.1, hp.2]

private theorem bernoulli_centered_integral (p : Set.Icc (0 : ℝ) 1) :
    ∫ b : Bool, ((if b then (1 : ℝ) else 0) - p.val)
      ∂bernoulliMeasure true false p = 0 := by
  rw [integral_bernoulliMeasure]
  simp only [Bool.false_eq_true, ↓reduceIte, smul_eq_mul, zero_sub]
  ring

private theorem bernoulli_centered_sq_integral (p : Set.Icc (0 : ℝ) 1) :
    ∫ b : Bool, ((if b then (1 : ℝ) else 0) - p.val) ^ 2
      ∂bernoulliMeasure true false p = p.val * (1 - p.val) := by
  rw [integral_bernoulliMeasure]
  simp only [Bool.false_eq_true, ↓reduceIte, smul_eq_mul, zero_sub]
  ring

private theorem lindeberg_of_uniform_bound {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → ℕ → Ω → ℝ) (μ : Measure Ω) (b : ℕ → ℝ)
    (hbound : ∀ n k ω, |X n k ω| ≤ b n) (hb : Tendsto b atTop (𝓝 0)) :
    LindebergConditionTriangular X μ := by
  intro ε hε
  apply tendsto_const_nhds.congr'
  filter_upwards [hb.eventually (gt_mem_nhds hε)] with n hn
  have hset : ∀ k, {ω | ε < |X n k ω|} = ∅ := by
    intro k
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact not_lt.mpr ((hbound n k ω).trans hn.le)
  simp [hset]

private theorem clt_finite_rows {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ → ℕ)
    (X : ℕ → ℕ → Ω → ℝ)
    (hind : ∀ n, iIndepFun (X n) μ)
    (hmeas : ∀ n k, Measurable (X n k))
    (hmean : ∀ n k, ∫ ω, X n k ω ∂μ = 0)
    (hint : ∀ n k, Integrable (fun ω => (X n k ω) ^ 2) μ)
    (hvar : Tendsto (fun n => ∑ k ∈ Finset.range (m n),
      ∫ ω, (X n k ω) ^ 2 ∂μ) atTop (𝓝 1))
    (b : ℕ → ℝ) (hbound : ∀ n k ω, |X n k ω| ≤ b n)
    (hb : Tendsto b atTop (𝓝 0)) :
    ∀ f : ℝ →ᵇ ℝ,
      Tendsto (fun n => ∫ x, f x ∂(μ.map (fun ω =>
        ∑ k ∈ Finset.range (m n), X n k ω)))
        atTop (𝓝 (∫ x, f x ∂gaussianReal 0 1)) := by
  classical
  let τ : ℕ → ℕ := fun n => n + 1 + ∑ i ∈ Finset.range (n + 1), m i
  have hτn : ∀ n, n ≤ τ n := fun n => by dsimp [τ]; omega
  have hτm : ∀ n, m n ≤ τ n := by
    intro n
    have h := Finset.single_le_sum (fun i (_ : i ∈ Finset.range (n + 1)) =>
      Nat.zero_le (m i)) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    dsimp [τ]
    omega
  have hτ : StrictMono τ := by
    apply strictMono_nat_of_lt_succ
    intro n
    simp only [τ, Finset.sum_range_succ]
    omega
  have hτlim : Tendsto τ atTop atTop := hτ.tendsto_atTop
  let r : ℕ → ℕ := fun k => Nat.findGreatest (fun n => τ n ≤ k) k
  have hr : Tendsto r atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (τ n)] with k hk
    exact Nat.le_findGreatest ((hτn n).trans hk) hk
  have hrspec : ∀ k, τ 0 ≤ k → τ (r k) ≤ k := by
    intro k hk
    exact Nat.findGreatest_spec (P := fun n => τ n ≤ k) (Nat.zero_le k) hk
  have hrτ : ∀ n, r (τ n) = n := by
    intro n
    apply Nat.findGreatest_eq_iff.mpr
    refine ⟨hτn n, fun _ => le_rfl, ?_⟩
    intro j hj _ hjτ
    exact (hτ hj).not_ge hjτ
  let Y : ℕ → ℕ → Ω → ℝ := fun k j ω =>
    if τ 0 ≤ k ∧ j < m (r k) then X (r k) j ω else 0
  have hsum : ∀ k, τ 0 ≤ k → ∀ ω,
      ∑ j ∈ Finset.range k, Y k j ω =
        ∑ j ∈ Finset.range (m (r k)), X (r k) j ω := by
    intro k hk ω
    have hm : m (r k) ≤ k := (hτm _).trans (hrspec k hk)
    rw [← Finset.sum_subset (Finset.range_mono hm)
      (fun j _ hjm => by
        have hjm' : ¬j < m (r k) := by simpa only [Finset.mem_range] using hjm
        simp [Y, hk, hjm'])]
    exact Finset.sum_congr rfl (fun j hj => by simp [Y, hk, Finset.mem_range.mp hj])
  have hYind : ∀ k, iIndepFun (Y k) μ := by
    intro k
    exact (hind (r k)).comp
      (fun j (z : ℝ) => if τ 0 ≤ k ∧ j < m (r k) then z else 0)
      (fun j => by split_ifs <;> fun_prop)
  have hYmeas : ∀ k j, Measurable (Y k j) := by
    intro k j
    dsimp [Y]
    split_ifs <;> first | exact hmeas _ _ | exact measurable_const
  have hYmean : ∀ k j, ∫ ω, Y k j ω ∂μ = 0 := by
    intro k j
    dsimp [Y]
    split_ifs <;> first | exact hmean _ _ | simp
  have hYint : ∀ k j, Integrable (fun ω => (Y k j ω) ^ 2) μ := by
    intro k j
    dsimp [Y]
    split_ifs <;> first | exact hint _ _ | exact integrable_const _
  have hYvar : Tendsto (fun k => ∑ j ∈ Finset.range k,
      ∫ ω, (Y k j ω) ^ 2 ∂μ) atTop (𝓝 ((1 : ℝ) ^ 2)) := by
    simp only [one_pow]
    apply (hvar.comp hr).congr'
    filter_upwards [eventually_ge_atTop (τ 0)] with k hk
    have hm : m (r k) ≤ k := (hτm _).trans (hrspec k hk)
    rw [← Finset.sum_subset (Finset.range_mono hm)
      (fun j _ hjm => by
        have hjm' : ¬j < m (r k) := by simpa only [Finset.mem_range] using hjm
        simp [Y, hk, hjm'])]
    exact Finset.sum_congr rfl (fun j hj => by simp [Y, hk, Finset.mem_range.mp hj])
  have hYbound : ∀ k j ω, |Y k j ω| ≤ b (r k) := by
    intro k j ω
    dsimp [Y]
    split_ifs
    · exact hbound _ _ _
    · simpa only [abs_zero] using (abs_nonneg (X (r k) j ω)).trans (hbound _ _ _)
  have hclt := lindeberg_feller_clt_triangular Y
    (fun k => iIndepFun.precomp (g := fun j : Finset.range k => (j : ℕ))
      Subtype.val_injective (hYind k))
    (fun k j _ => hYmeas k j) (fun k j _ => hYmean k j)
    (fun k j _ => hYint k j) 1 zero_lt_one hYvar
    (lindeberg_of_uniform_bound Y μ (b ∘ r) hYbound (hb.comp hr))
  have hnorm : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : NNReal) = 1 := by ext; simp
  rw [hnorm] at hclt
  intro f
  apply ((hclt f).comp hτlim).congr'
  filter_upwards with n
  have hk : τ 0 ≤ τ n := hτ.monotone (Nat.zero_le n)
  simp only [Function.comp_apply, hsum _ hk, hrτ]

private theorem variance_eq_sum_roots (p : ℝ[X]) (hsplit : p.Splits)
    (hroot : ∀ r ∈ p.roots, r ≤ 0) (hp : p.eval 1 ≠ 0) :
    p.derivative.eval 1 / p.eval 1 +
      p.derivative.derivative.eval 1 / p.eval 1 -
      (p.derivative.eval 1 / p.eval 1) ^ 2 =
      (p.roots.map fun r => (1 / (1 - r)) * (1 - 1 / (1 - r))).sum := by
  classical
  have hrne : ∀ r ∈ p.roots, (1 : ℝ) - r ≠ 0 := by
    intro r hr
    have := hroot r hr
    linarith
  have hder : HasDerivAt (fun x : ℝ => (p.roots.map fun r => 1 / (x - r)).sum)
      (-(p.roots.map fun r => (1 / (1 - r)) ^ 2).sum) 1 := by
    simp_rw [Finset.sum_multiset_map_count]
    have h := HasDerivAt.fun_sum (u := p.roots.toFinset) (fun r hr =>
      ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).div
        ((hasDerivAt_id (1 : ℝ)).sub_const r)
        (hrne r (Multiset.mem_toFinset.mp hr))).const_mul (p.roots.count r : ℝ))
    convert h using 1
    · simp only [nsmul_eq_mul, Pi.div_apply, id_eq]
    · simp only [nsmul_eq_mul, zero_mul, one_mul, zero_sub, neg_div,
        one_div, inv_pow, Finset.sum_neg_distrib, mul_neg, id_eq]
  have hprod := (p.hasDerivAt 1).mul hder
  have hne : ∀ᶠ x in 𝓝 (1 : ℝ), p.eval x ≠ 0 :=
    IsOpen.mem_nhds (isOpen_ne_fun p.continuous continuous_const) hp
  have heq : (fun x : ℝ => p.derivative.eval x) =ᶠ[𝓝 1]
      (fun x : ℝ => p.eval x * (p.roots.map fun r => 1 / (x - r)).sum) := by
    filter_upwards [hne] with x hx
    exact hsplit.eval_derivative_eq_eval_mul_sum hx
  have hd := (p.derivative.hasDerivAt 1).unique (hprod.congr_of_eventuallyEq heq)
  have hm := hsplit.eval_derivative_div_eval_of_ne_zero hp
  have hdd : p.derivative.derivative.eval 1 / p.eval 1 =
      (p.derivative.eval 1 / p.eval 1) ^ 2 -
        (p.roots.map fun r => (1 / (1 - r)) ^ 2).sum := by
    rw [hd, ← hm]
    field_simp
    ring
  have hs : (p.roots.map fun r => (1 / (1 - r)) * (1 - 1 / (1 - r))).sum =
      (p.roots.map fun r => 1 / (1 - r)).sum -
        (p.roots.map fun r => (1 / (1 - r)) ^ 2).sum := by
    rw [← Multiset.sum_map_sub]
    congr 1
    apply Multiset.map_congr rfl
    intro r _
    ring
  rw [hdd, hs, ← hm]
  ring

private noncomputable def coinProduct (p : ℕ × ℕ → Set.Icc (0 : ℝ) 1) :
    Measure (ℕ × ℕ → Bool) :=
  Measure.infinitePi (fun i => bernoulliMeasure true false (p i))

private theorem integral_coinProduct (p : ℕ × ℕ → Set.Icc (0 : ℝ) 1)
    (i : ℕ × ℕ) (f : Bool → ℝ) :
    ∫ ω, f (ω i) ∂coinProduct p = ∫ b, f b ∂bernoulliMeasure true false (p i) := by
  have h := integral_map (μ := coinProduct p) (measurable_pi_apply i).aemeasurable
    (measurable_of_finite f).aestronglyMeasurable
  rw [coinProduct, Measure.infinitePi_map_eval] at h
  exact h.symm

private theorem bernoulli_rows_cdf (p : ℕ × ℕ → Set.Icc (0 : ℝ) 1) (m : ℕ → ℕ)
    (v : ℕ → ℝ)
    (hv : ∀ n, v n = ∑ j ∈ Finset.range (m n), (p (n, j)).val * (1 - (p (n, j)).val))
    (hvinfty : Tendsto v atTop atTop) (x : ℝ) :
    Tendsto (fun n => (coinProduct p {ω |
        ((∑ j ∈ Finset.range (m n), (if ω (n, j) then (1 : ℝ) else 0)) -
          ∑ j ∈ Finset.range (m n), (p (n, j)).val) / Real.sqrt (v n) ≤ x}).toReal)
      atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
  classical
  let μ := coinProduct p
  have : IsProbabilityMeasure μ := by dsimp [μ, coinProduct]; infer_instance
  let X : ℕ → ℕ → (ℕ × ℕ → Bool) → ℝ := fun n j ω =>
    ((if ω (n, j) then (1 : ℝ) else 0) - (p (n, j)).val) / Real.sqrt (v n)
  have hmeas : ∀ n j, Measurable (X n j) := by
    intro n j
    dsimp [X]
    apply Measurable.div_const
    apply Measurable.sub _ measurable_const
    exact Measurable.ite
      ((measurableSet_singleton true).preimage (measurable_pi_apply (n, j)))
      measurable_const measurable_const
  have hind : ∀ n, iIndepFun (X n) μ := by
    intro n
    have h := iIndepFun_infinitePi (P := fun i => bernoulliMeasure true false (p i))
      (X := fun _ (b : Bool) => b) (fun _ => measurable_id)
    have hrow := iIndepFun.precomp (g := fun j => (n, j))
      (fun i j h => Prod.mk.inj h |>.2) h
    exact hrow.comp
      (fun j b => ((if b then (1 : ℝ) else 0) - (p (n, j)).val) / Real.sqrt (v n))
      (fun _ => measurable_of_finite _)
  have hmean : ∀ n j, ∫ ω, X n j ω ∂μ = 0 := by
    intro n j
    change (∫ ω, ((if ω (n, j) then (1 : ℝ) else 0) - (p (n, j)).val) /
      Real.sqrt (v n) ∂coinProduct p) = 0
    rw [integral_div, integral_coinProduct p (n, j)
      (fun b => (if b then (1 : ℝ) else 0) - (p (n, j)).val),
      bernoulli_centered_integral, zero_div]
  have hbound : ∀ n j ω, |X n j ω| ≤ 1 / Real.sqrt (v n) := by
    intro n j ω
    dsimp [X]
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right
      (centered_bernoulli_bound _ (p (n, j)).property _) (Real.sqrt_nonneg _)
  have hint : ∀ n j, Integrable (fun ω => (X n j ω) ^ 2) μ := by
    intro n j
    apply Integrable.of_bound (hmeas n j |>.pow_const 2).aestronglyMeasurable
      ((1 / Real.sqrt (v n)) ^ 2)
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hbound n j ω)
  have hsecond : ∀ n j, ∫ ω, (X n j ω) ^ 2 ∂μ =
      (p (n, j)).val * (1 - (p (n, j)).val) / (Real.sqrt (v n)) ^ 2 := by
    intro n j
    change (∫ ω, (((if ω (n, j) then (1 : ℝ) else 0) - (p (n, j)).val) /
      Real.sqrt (v n)) ^ 2 ∂coinProduct p) = _
    simp_rw [div_pow]
    rw [integral_div, integral_coinProduct p (n, j)
      (fun b => ((if b then (1 : ℝ) else 0) - (p (n, j)).val) ^ 2),
      bernoulli_centered_sq_integral]
  have hvar : Tendsto (fun n => ∑ j ∈ Finset.range (m n),
      ∫ ω, (X n j ω) ^ 2 ∂μ) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hvinfty.eventually_gt_atTop 0] with n hn
    simp_rw [hsecond, ← Finset.sum_div, ← hv n, Real.sq_sqrt hn.le]
    exact (div_self hn.ne').symm
  have hb : Tendsto (fun n => 1 / Real.sqrt (v n)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hvinfty)
  have hclt := clt_finite_rows μ m X hind hmeas hmean hint hvar
    (fun n => 1 / Real.sqrt (v n)) hbound hb
  have hsummeas : ∀ n, Measurable (fun ω => ∑ j ∈ Finset.range (m n), X n j ω) :=
    fun n => Finset.measurable_sum _ (fun j _ => hmeas n j)
  let μn : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨μ.map (fun ω => ∑ j ∈ Finset.range (m n), X n j ω),
      ⟨by rw [Measure.map_apply (hsummeas n) MeasurableSet.univ, Set.preimage_univ]; simp⟩⟩
  let γ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have hweak : Tendsto μn atTop (𝓝 γ) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hclt
  have hfront : (γ : Measure ℝ) (frontier (Set.Iic x)) = 0 := by
    rw [frontier_Iic]
    change gaussianReal 0 1 {x} = 0
    have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) (by norm_num)
    exact measure_singleton x
  have hcont := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hfront
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top (γ : Measure ℝ) (Set.Iic x))).comp hcont
  rw [cdf_eq_real]
  apply hreal.congr'
  filter_upwards with n
  change ((μ.map (fun ω => ∑ j ∈ Finset.range (m n), X n j ω)) (Set.Iic x)).toReal = _
  rw [Measure.map_apply (hsummeas n) measurableSet_Iic]
  congr 2
  ext ω
  simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, X,
    ← Finset.sum_div, Finset.sum_sub_distrib]

private theorem normalized_coeff_product (d : ℕ) (r : Fin d → ℝ)
    (hroot : ∀ i, r i ≤ 0) (j : ℕ) (hj : j ≤ d) :
    ((∏ i : Fin d, (X + C (-r i))).coeff j) / (∏ i : Fin d, (1 - r i)) =
      ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard j,
        (∏ i ∈ A, 1 / (1 - r i)) *
          (∏ i ∈ Finset.univ \ A, (1 - 1 / (1 - r i))) := by
  classical
  have hden : ∀ i, (1 : ℝ) - r i ≠ 0 := by
    intro i
    have := hroot i
    linarith
  have hterm : ∀ A : Finset (Fin d),
      (∏ i ∈ A, 1 / (1 - r i)) *
        (∏ i ∈ Finset.univ \ A, (1 - 1 / (1 - r i))) =
      (∏ i ∈ Finset.univ \ A, -r i) / (∏ i : Fin d, (1 - r i)) := by
    intro A
    have heach : ∀ i, (1 : ℝ) - 1 / (1 - r i) = (-r i) * (1 / (1 - r i)) := by
      intro i
      field_simp [hden i]
      ring
    simp_rw [heach]
    rw [Finset.prod_mul_distrib]
    have hp := Finset.prod_sdiff (f := fun i => 1 / (1 - r i))
      (Finset.subset_univ A)
    calc
      _ = (∏ i ∈ Finset.univ \ A, -r i) *
          ((∏ i ∈ Finset.univ \ A, 1 / (1 - r i)) * ∏ i ∈ A, 1 / (1 - r i)) := by ring
      _ = (∏ i ∈ Finset.univ \ A, -r i) * ∏ i : Fin d, 1 / (1 - r i) := by rw [hp]
      _ = _ := by
        simp_rw [one_div]
        rw [Finset.prod_inv_distrib, div_eq_mul_inv]
  simp_rw [hterm]
  rw [Finset.prod_X_add_C_coeff _ _ (by simpa using hj), ← Finset.sum_div]
  congr 1
  apply Finset.sum_bij (fun A _ => Finset.univ \ A)
  · intro A hA
    have hcard : A.card = d - j := by
      simpa only [Finset.card_univ, Fintype.card_fin] using (Finset.mem_powersetCard.mp hA).2
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
      Fintype.card_fin, hcard]
    omega
  · intro A _ B _ h
    have hh := congrArg (fun t : Finset (Fin d) => Finset.univ \ t) h
    simpa using hh
  · intro A hA
    refine ⟨Finset.univ \ A, ?_, ?_⟩
    · have hcard := (Finset.mem_powersetCard.mp hA).2
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
        Fintype.card_fin, hcard]
    · simp
  · intro A _
    simp

private theorem normalized_coeff_roots (p : ℝ[X]) (hsplit : p.Splits)
    (hroot : ∀ r ∈ p.roots, r ≤ 0) (hp : p.eval 1 ≠ 0)
    (j : ℕ) (hj : j ≤ p.roots.toList.length) :
    let l := p.roots.toList
    let r : Fin l.length → ℝ := l.get
    p.coeff j / p.eval 1 =
      ∑ A ∈ (Finset.univ : Finset (Fin l.length)).powersetCard j,
        (∏ i ∈ A, 1 / (1 - r i)) *
          (∏ i ∈ Finset.univ \ A, (1 - 1 / (1 - r i))) := by
  classical
  dsimp only
  let l := p.roots.toList
  let r : Fin l.length → ℝ := l.get
  have hl : (List.ofFn r : Multiset ℝ) = p.roots := by
    change (List.ofFn l.get : Multiset ℝ) = p.roots
    rw [List.ofFn_get]
    exact Multiset.coe_toList _
  have hr : ∀ i, r i ≤ 0 := by
    intro i
    have hmem : r i ∈ p.roots.toList := List.get_mem _ _
    exact hroot _ (Multiset.mem_toList.mp hmem)
  have hf : p = C p.leadingCoeff * ∏ i : Fin l.length, (X + C (-r i)) := by
    conv_lhs => rw [hsplit.eq_prod_roots]
    rw [← hl]
    simp only [Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn,
      C_neg, sub_eq_add_neg, Function.comp_apply]
  have hlead : p.leadingCoeff ≠ 0 := by
    intro hz
    have hz' := Polynomial.leadingCoeff_eq_zero.mp hz
    simp [hz'] at hp
  have he : p.eval 1 = p.leadingCoeff * ∏ i : Fin l.length, (1 - r i) := by
    conv_lhs => rw [hf]
    simp only [eval_mul, eval_C, eval_prod, eval_add, eval_X, ← sub_eq_add_neg]
  conv_lhs => arg 1; rw [hf, coeff_C_mul]
  rw [he, mul_div_mul_left _ _ hlead]
  exact normalized_coeff_product l.length r hr j hj

private theorem coefficient_sum_eq_probability (q : ℝ[X]) (hsplit : q.Splits)
    (hroot : ∀ r ∈ q.roots, r ≤ 0) (hq : q.eval 1 ≠ 0)
    (p : ℕ × ℕ → Set.Icc (0 : ℝ) 1) (n : ℕ)
    (hprob : ∀ i : Fin q.roots.toList.length,
      (p (n, i)).val = 1 / (1 - q.roots.toList.get i)) (a b x : ℝ) :
    (∑ j ∈ Finset.range (q.natDegree + 1) with
        (((j : ℕ) : ℝ) - a) / b ≤ x, q.coeff j) / q.eval 1 =
      (coinProduct p {ω | ((∑ j ∈ Finset.range q.roots.toList.length,
        (if ω (n, j) then (1 : ℝ) else 0)) - a) / b ≤ x}).toReal := by
  classical
  let m := q.roots.toList.length
  let μ := coinProduct p
  have : IsProbabilityMeasure μ := by dsimp [μ, coinProduct]; infer_instance
  let B : Fin m → (ℕ × ℕ → Bool) → ℕ := fun i ω => if ω (n, i) then 1 else 0
  have hmeas : ∀ i, Measurable (B i) := by
    intro i
    exact (measurable_of_finite (fun b : Bool => if b then (1 : ℕ) else 0)).comp
      (measurable_pi_apply (n, (i : ℕ)))
  have hBern : ∀ i, IsBernoulliRV (B i) μ (p (n, i)).val := by
    intro i
    refine ⟨(p (n, i)).property, ⟨(hmeas i).aemeasurable, ?_⟩⟩
    change (coinProduct p).map
      ((fun b : Bool => if b then (1 : ℕ) else 0) ∘ (fun ω => ω (n, i))) = _
    rw [← Measure.map_map
      (measurable_of_finite (fun b : Bool => if b then (1 : ℕ) else 0))
      (measurable_pi_apply (n, (i : ℕ)))]
    rw [coinProduct, Measure.infinitePi_map_eval, map_bernoulliMeasure]
    simp only [Bool.false_eq_true, ↓reduceIte]
  have hind : iIndepFun B μ := by
    have h := iIndepFun_infinitePi (P := fun i => bernoulliMeasure true false (p i))
      (X := fun _ (b : Bool) => if b then (1 : ℕ) else 0)
      (fun _ => measurable_of_finite _)
    exact iIndepFun.precomp (g := fun i : Fin m => (n, (i : ℕ)))
      (fun i j hij => Fin.ext (Prod.mk.inj hij).2) h
  let S : (ℕ × ℕ → Bool) → ℕ := fun ω => ∑ i : Fin m, B i ω
  have hSmeas : Measurable S := Finset.measurable_sum _ (fun i _ => hmeas i)
  have hSle : ∀ ω, S ω ≤ m := by
    intro ω
    calc
      S ω ≤ ∑ i : Fin m, (1 : ℕ) := Finset.sum_le_sum (fun i _ => by
        dsimp [B]; split_ifs <;> simp)
      _ = m := by simp
  have hSreal : ∀ ω, (S ω : ℝ) =
      ∑ j ∈ Finset.range m, (if ω (n, j) then (1 : ℝ) else 0) := by
    intro ω
    dsimp [S, B]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Fin.sum_univ_eq_sum_range
      (fun j : ℕ => if ω (n, j) then (1 : ℝ) else 0) m
  have hmass : ∀ j, j ≤ m → q.coeff j / q.eval 1 = μ.real (S ⁻¹' {j}) := by
    intro j hj
    have h := bernoulli_sum_pmf hBern hind hmeas j
    simp_rw [hprob] at h
    exact (normalized_coeff_roots q hsplit hroot hq j hj).trans h.symm
  have hdegree : q.natDegree = m := by
    simpa only [m, Multiset.length_toList] using hsplit.natDegree_eq_card_roots
  rw [hdegree, Finset.sum_div]
  let s := (Finset.range (m + 1)).filter (fun j : ℕ => ((j : ℝ) - a) / b ≤ x)
  change (∑ j ∈ s, q.coeff j / q.eval 1) = _
  have hs : S ⁻¹' (s : Set ℕ) = {ω |
      ((∑ j ∈ Finset.range m, (if ω (n, j) then (1 : ℝ) else 0)) - a) / b ≤ x} := by
    ext ω
    simp only [Set.mem_preimage, Finset.mem_coe, s, Finset.mem_filter, Finset.mem_range,
      Set.mem_ofPred_eq, ← hSreal ω]
    exact and_iff_right (Nat.lt_succ_of_le (hSle ω))
  calc
    _ = ∑ j ∈ s, μ.real (S ⁻¹' {j}) := Finset.sum_congr rfl (fun j hj =>
      hmass j (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)))
    _ = μ.real (S ⁻¹' (s : Set ℕ)) := sum_measureReal_preimage_singleton s
      (fun j _ => hSmeas (measurableSet_singleton j))
    _ = _ := by rw [hs]; rfl

private theorem root_getD_nonpos (q : ℝ[X]) (hroot : ∀ r ∈ q.roots, r ≤ 0) (j : ℕ) :
    q.roots.toList.getD j 0 ≤ 0 := by
  by_cases hj : j < q.roots.toList.length
  · rw [List.getD_eq_getElem q.roots.toList (0 : ℝ) hj]
    exact hroot _ (Multiset.mem_toList.mp (List.getElem_mem hj))
  · rw [List.getD_eq_default q.roots.toList (0 : ℝ) (Nat.le_of_not_gt hj)]

private theorem sum_roots_getD (q : ℝ[X]) (f : ℝ → ℝ) :
    (q.roots.map f).sum =
      ∑ j ∈ Finset.range q.roots.toList.length, f (q.roots.toList.getD j 0) := by
  classical
  let l := q.roots.toList
  have hl : (List.ofFn l.get : Multiset ℝ) = q.roots := by
    rw [List.ofFn_get]
    exact Multiset.coe_toList _
  conv_lhs => rw [← hl]
  simp only [Multiset.map_coe, List.map_ofFn, Multiset.sum_coe, List.sum_ofFn,
    Function.comp_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun j => f (l.getD j 0)) l.length]
  apply Finset.sum_congr rfl
  intro i _
  rw [List.getD_eq_get l (0 : ℝ) i]

/-- **Central limit theorem for polynomials with nonpositive real zeros.** Let $(Q_n)_{n \ge 0}$
be real polynomials such that every $Q_n$ has only real zeros and all of them are $\le 0$. Put
$\mu_n = Q_n'(1) / Q_n(1)$ and $\sigma_n^2 = Q_n'(1) / Q_n(1) + Q_n''(1) / Q_n(1) - \mu_n^2$, and
let $\sigma_n = \sqrt{\sigma_n^2}$. If $\sigma_n^2 \to \infty$ as $n \to \infty$, then for every
real $x$, the sum of the coefficients of $X^j$ in $Q_n$ over the indices $0 \le j \le \deg Q_n$
with $(j - \mu_n) / \sigma_n \le x$, divided by $Q_n(1)$, tends to $\Phi(x)$ as $n \to \infty$,
where $\Phi$ is the distribution function of the standard normal distribution.

The source asks for negative zeros; zeros at $0$ are also allowed here, since $Q_n = X^m R_n$ only
shifts the coefficient distribution by $m$ and leaves $\sigma_n^2$ unchanged. The local limit
theorem that accompanies this result in the source is not stated.

Source: Moussa Benoumhani, *The Distribution of the Number of Fixed Points in k-Permutations*,
INTEGERS 24 (2024), Article A54, Theorem 5 (`integers-2024-A54-thm-5`). -/
public theorem coeff_tendsto_gaussian_cdf_of_neg_real_roots (Q : ℕ → ℝ[X])
    (hsplit : ∀ n, (Q n).Splits) (hnonpos : ∀ n, ∀ r ∈ (Q n).roots, r ≤ 0) :
    let μ : ℕ → ℝ := fun n => (Q n).derivative.eval 1 / (Q n).eval 1
    let σ2 : ℕ → ℝ := fun n =>
      (Q n).derivative.eval 1 / (Q n).eval 1 +
        (Q n).derivative.derivative.eval 1 / (Q n).eval 1 - μ n ^ 2
    Tendsto σ2 atTop atTop → ∀ x : ℝ,
      Tendsto (fun n => (∑ j ∈ Finset.range ((Q n).natDegree + 1) with
          (((j : ℕ) : ℝ) - μ n) / Real.sqrt (σ2 n) ≤ x, (Q n).coeff j) / (Q n).eval 1)
        atTop (𝓝 (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x))
    := by
  classical
  dsimp only
  intro hvar x
  let μ : ℕ → ℝ := fun n => (Q n).derivative.eval 1 / (Q n).eval 1
  let σ2 : ℕ → ℝ := fun n =>
    (Q n).derivative.eval 1 / (Q n).eval 1 +
      (Q n).derivative.derivative.eval 1 / (Q n).eval 1 - μ n ^ 2
  change Tendsto (fun n => (∑ j ∈ Finset.range ((Q n).natDegree + 1) with
    (((j : ℕ) : ℝ) - μ n) / Real.sqrt (σ2 n) ≤ x, (Q n).coeff j) / (Q n).eval 1)
    atTop (𝓝 (cdf (gaussianReal 0 1) x))
  let p : ℕ × ℕ → Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨1 / (1 - (Q i.1).roots.toList.getD i.2 0),
      root_parameter _ (root_getD_nonpos (Q i.1) (hnonpos i.1) i.2)⟩
  let m : ℕ → ℕ := fun n => (Q n).roots.toList.length
  let M : ℕ → ℝ := fun n => ∑ j ∈ Finset.range (m n), (p (n, j)).val
  let V : ℕ → ℝ := fun n =>
    ∑ j ∈ Finset.range (m n), (p (n, j)).val * (1 - (p (n, j)).val)
  have hM : ∀ n, (Q n).eval 1 ≠ 0 → μ n = M n := by
    intro n hn
    exact ((hsplit n).eval_derivative_div_eval_of_ne_zero hn).trans
      (sum_roots_getD (Q n) (fun r => 1 / (1 - r)))
  have hV : ∀ n, (Q n).eval 1 ≠ 0 → σ2 n = V n := by
    intro n hn
    exact (variance_eq_sum_roots (Q n) (hsplit n) (hnonpos n) hn).trans
      (sum_roots_getD (Q n) (fun r => (1 / (1 - r)) * (1 - 1 / (1 - r))))
  have hne := eventually_eval_one_ne_zero Q hvar
  have hVinfty : Tendsto V atTop atTop := hvar.congr' (hne.mono (fun n hn => hV n hn))
  have hlimit := bernoulli_rows_cdf p m V (fun _ => rfl) hVinfty x
  apply hlimit.congr'
  filter_upwards [hne] with n hn
  have hMn := hM n hn
  dsimp only [M] at hMn
  rw [← hMn, ← hV n hn]
  have hprob : ∀ i : Fin (Q n).roots.toList.length,
      (p (n, i)).val = 1 / (1 - (Q n).roots.toList.get i) := by
    intro i
    dsimp only [p]
    rw [List.getD_eq_get (Q n).roots.toList (0 : ℝ) i]
  exact (coefficient_sum_eq_probability (Q n) (hsplit n) (hnonpos n) hn p n hprob
    (μ n) (Real.sqrt (σ2 n)) x).symm

end

end MetaMathlibExt
