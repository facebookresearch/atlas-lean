/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.PreliminaryLogLinearBias
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import MathlibExt.Probability.LindebergFeller
import Mathlib.MeasureTheory.Order.Group.Lattice

/-!
# Asymptotic normality of a preliminary slope estimator

Fix a taxon `j` and a covariate `k` other than the intercept `k₀`. For each sample size `n`
with `(X n)ᵀ * X n` invertible, the preliminary slope estimator `β^*_{jk}` minus
`b_{jk} + δ_{n,k}` is the weighted sum `∑ i, (B_n)_{ki} e_{n,ij}` of the errors, with weights
from the least-squares matrix `B_n`; centering the errors does not change it, because the slope
weights sum to zero. For independent errors, the `(k, k)` entry of the sandwich matrix is the
variance of that sum. The uniform `(2 + η)`-moment bound, the variance floor `σ₀` and the
condition that no sample dominates the slope weights give the Lyapunov condition, so the
Lindeberg–Feller theorem gives convergence in distribution of the sum, divided by the square
root of that sandwich entry, to the standard normal law.

* `tendstoInDistribution_prelimBeta_slope`: the preliminary slope estimator minus
  `b_{jk} + δ_{n,k}`, divided by the square root of the `(k, k)` sandwich entry, converges in
  distribution to `N(0, 1)`.

Source: H. Lin and S. D. Peddada, “Multigroup analysis of compositions of microbiomes with
covariate adjustments and repeated measures”, *Nature Methods* 21 (2024), 83–91, Methods,
equations (8), (9) and (12). <https://doi.org/10.1038/s41592-023-02092-7>
-/

@[expose] public section

namespace Domains.Biology.Omics.PreliminaryLogLinearBiasTendstoInDistributionPrelimBetaSlope

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology ENNReal BigOperators
open Domains.Biology.Omics.PreliminaryLogLinearBias MathlibExt.Probability.Statistics.LinearModel

/-- Integrability from a `(2 + η)`-moment: on a probability space a finite
`ENNReal.ofReal (2 + η)` moment gives integrability. -/
private theorem integrable_of_memLp_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {η : ℝ} (hη : 0 < η)
    (hf : MemLp f (ENNReal.ofReal (2 + η)) μ) : Integrable f μ :=
  hf.integrable (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith))

/-- Square-integrability from a `(2 + η)`-moment. -/
private theorem integrable_sq_of_memLp_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {η : ℝ} (hη : 0 < η)
    (hf : MemLp f (ENNReal.ofReal (2 + η)) μ) : Integrable (fun ω => f ω ^ 2) μ :=
  ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp
    (hf.mono_exponent (by
      have h : (2 : ℝ) ≤ 2 + η := by linarith
      simpa using ENNReal.ofReal_le_ofReal h)))

/-- Splitting a `(2 + η)`-power of a weight: `|a| ^ (2 + η) = a ^ 2 * |a| ^ η`,
then bounding `|a| ^ η` by `B ^ (η / 2)` when `a ^ 2 ≤ B`. -/
private lemma abs_rpow_two_add_le {a B η : ℝ} (hη : 0 < η) (h : a ^ 2 ≤ B) :
    |a| ^ (2 + η) ≤ a ^ 2 * B ^ (η / 2) := by
  have hsplit : |a| ^ (2 + η) = |a| ^ (2 : ℝ) * |a| ^ η :=
    Real.rpow_add' (abs_nonneg a) (by linarith)
  rw [hsplit, Real.rpow_two, sq_abs]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
  have hbase : |a| ^ η = (a ^ 2) ^ (η / 2) := by
    rw [← sq_abs a, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg a)]
    congr 1
    push_cast
    ring
  rw [hbase]
  exact Real.rpow_le_rpow (sq_nonneg a) h (by positivity)

/-- Truncation bound: the second moment on `{ε < |X|}` is at most
`ε ^ (-η)` times the `(2 + η)`-moment. -/
private lemma integral_truncation_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε)
    (hint2 : Integrable (fun ω => (X ω) ^ 2) μ)
    (hintr : Integrable (fun ω => |X ω| ^ (2 + η)) μ) :
    ∫ ω, (X ω) ^ 2 * Set.indicator {ω' | ε < |X ω'|} 1 ω ∂μ
      ≤ ε ^ (-η) * ∫ ω, |X ω| ^ (2 + η) ∂μ := by
  have hset : MeasurableSet {ω' : Ω | ε < |X ω'|} :=
    measurableSet_Ioi.preimage (Measurable.abs hX)
  have hRHS : Integrable (fun ω => ε ^ (-η) * |X ω| ^ (2 + η)) μ :=
    hintr.const_mul _
  rw [← integral_const_mul]
  refine integral_mono_ae ?_ hRHS ?_
  · apply hint2.mono' _ _
    · exact ((hX.pow_const 2).mul
        ((measurable_const.indicator) hset)).aestronglyMeasurable
    · filter_upwards with ω
      have h01 : Set.indicator {ω' : Ω | ε < |X ω'|} (1 : Ω → ℝ) ω = 0 ∨
          Set.indicator {ω' : Ω | ε < |X ω'|} (1 : Ω → ℝ) ω = 1 := by
        by_cases hm : ω ∈ {ω' : Ω | ε < |X ω'|}
        · exact Or.inr (Set.indicator_of_mem hm _)
        · exact Or.inl (Set.indicator_of_notMem hm _)
      rw [Real.norm_eq_abs, abs_mul]
      rcases h01 with h0 | h1
      · rw [h0]
        simp only [abs_zero, mul_zero]
        exact sq_nonneg _
      · rw [h1]
        simp only [abs_one, mul_one]
        rw [abs_of_nonneg (sq_nonneg _)]
  · filter_upwards with ω
    by_cases h : ε < |X ω|
    · have hmem : ω ∈ {ω' : Ω | ε < |X ω'|} := h
      rw [Set.indicator_of_mem hmem]
      simp only [Pi.one_apply, mul_one]
      have hpow : |X ω| ^ (2 + η) = (X ω) ^ 2 * |X ω| ^ η := by
        rw [Real.rpow_add' (abs_nonneg _) (by linarith), Real.rpow_two, sq_abs]
      have hge : ε ^ η ≤ |X ω| ^ η :=
        Real.rpow_le_rpow (le_of_lt hε) h.le (le_of_lt hη)
      have hpos : (0 : ℝ) < ε ^ η := Real.rpow_pos_of_pos hε η
      rw [Real.rpow_neg (le_of_lt hε), hpow]
      have hmain : X ω ^ 2 * ε ^ η ≤ X ω ^ 2 * |X ω| ^ η :=
        mul_le_mul_of_nonneg_left hge (sq_nonneg _)
      have hle : X ω ^ 2 ≤ (X ω ^ 2 * |X ω| ^ η) / ε ^ η := by
        rw [le_div_iff₀ hpos]
        linarith [hmain]
      rwa [div_eq_inv_mul] at hle
    · have hmem : ω ∉ {ω' : Ω | ε < |X ω'|} := h
      rw [Set.indicator_of_notMem hmem]
      simp only [mul_zero]
      apply mul_nonneg (Real.rpow_nonneg (le_of_lt hε) _)
      exact Real.rpow_nonneg (abs_nonneg _) _

/-- The standardized triangular array: weight times measurable error over the scale,
as a function of `k : ℕ` vanishing for `k ≥ n`. -/
private noncomputable def stdArray {Ω : Type*} [MeasurableSpace Ω] (w : (n : ℕ) → Fin n → ℝ)
    (e' : (n : ℕ) → Fin n → Ω → ℝ) (s : ℕ → ℝ) (n k : ℕ) : Ω → ℝ :=
  fun ω => if h : k < n then w n ⟨k, h⟩ * e' n ⟨k, h⟩ ω / s n else 0

private lemma stdArray_eq_of_mem {Ω : Type*} [MeasurableSpace Ω] (w : (n : ℕ) → Fin n → ℝ)
    (e' : (n : ℕ) → Fin n → Ω → ℝ) (s : ℕ → ℝ) (n : ℕ) (k : ℕ) (hk : k < n) :
    stdArray w e' s n k
      = fun ω => w n ⟨k, hk⟩ * e' n ⟨k, hk⟩ ω / s n := by
  funext ω
  simp only [stdArray, dite_eq_left hk]

/-- **Lyapunov CLT for weighted independent sums.** A standardized weighted sum of row-wise
independent mean-zero errors with `(2 + η)`-moments bounded by one constant `M` uniform over
the triangular array, variances bounded below by one constant `σ₀ > 0` uniform over the
triangular array, eventually positive weight-square sums and weights with no dominating
term converges in distribution to `N(0, 1)`. The proof applies
`lindeberg_feller_clt_triangular` to measurable versions of the errors. -/
private theorem tendstoInDistribution_standardized_sum
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (w : (n : ℕ) → Fin n → ℝ)
    (Z : (n : ℕ) → Ω → Fin n → ℝ)
    (hindep : ∀ n, iIndepFun (fun i ω => Z n ω i) μ)
    (hmean : ∀ n i, ∫ ω, Z n ω i ∂μ = 0)
    (η : ℝ) (hη : 0 < η)
    (hLp : ∀ n i, MemLp (fun ω => Z n ω i) (ENNReal.ofReal (2 + η)) μ)
    (M : ℝ) (hmom : ∀ n i, ∫ ω, |Z n ω i| ^ (2 + η) ∂μ ≤ M)
    (σ₀ : ℝ) (hσ₀ : 0 < σ₀)
    (hvar : ∀ n i, σ₀ ≤ variance (fun ω => Z n ω i) μ)
    (hsum : ∀ᶠ n in atTop, 0 < ∑ i, w n i ^ 2)
    (hlead : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, w n i ^ 2 ≤ ε * ∑ i', w n i' ^ 2) :
    TendstoInDistribution
      (fun n ω => (∑ i, w n i * Z n ω i) /
        Real.sqrt (∑ i, variance (fun ω => Z n ω i) μ * w n i ^ 2))
      atTop id (fun _ => μ) (gaussianReal 0 1) := by
  classical
  have haem : ∀ n i, AEMeasurable (fun ω => Z n ω i) μ :=
    fun n i => (hLp n i).aestronglyMeasurable.aemeasurable
  set e' : (n : ℕ) → Fin n → Ω → ℝ :=
    fun n i => AEMeasurable.mk (fun ω => Z n ω i) (haem n i) with he'
  have hmeas_e' : ∀ n i, Measurable (e' n i) := by
    intro n i
    simp only [he']
    exact (haem n i).measurable_mk
  have hae : ∀ n i, (fun ω => Z n ω i) =ᵐ[μ] e' n i := by
    intro n i
    simp only [he']
    exact (haem n i).ae_eq_mk
  have hint1 : ∀ n i, Integrable (fun ω => Z n ω i) μ :=
    fun n i => integrable_of_memLp_rpow hη (hLp n i)
  have hint_sq : ∀ n i, Integrable (fun ω => (Z n ω i) ^ 2) μ :=
    fun n i => integrable_sq_of_memLp_rpow hη (hLp n i)
  have hp0 : ENNReal.ofReal (2 + η) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have hint_rpow : ∀ n i, Integrable (fun ω => |Z n ω i| ^ (2 + η)) μ := by
    intro n i
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 2 + η)] using
      (hLp n i).integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have hint1' : ∀ n i, Integrable (e' n i) μ :=
    fun n i => (hint1 n i).congr (hae n i)
  have hint_sq' : ∀ n i, Integrable (fun ω => (e' n i ω) ^ 2) μ := by
    intro n i
    apply (hint_sq n i).congr
    exact (hae n i).fun_comp (fun x : ℝ => x ^ 2)
  have hint_rpow' : ∀ n i, Integrable (fun ω => |e' n i ω| ^ (2 + η)) μ := by
    intro n i
    apply (hint_rpow n i).congr
    exact (hae n i).fun_comp (fun x : ℝ => |x| ^ (2 + η))
  have hM : 0 ≤ M :=
    le_trans (integral_nonneg_of_ae (Filter.Eventually.of_forall fun ω =>
      Real.rpow_nonneg (abs_nonneg _) _)) (hmom 1 0)
  set s2 : ℕ → ℝ := fun n => ∑ i, variance (fun ω => Z n ω i) μ * w n i ^ 2 with hs2
  set s : ℕ → ℝ := fun n => Real.sqrt (s2 n) with hs
  have hσ₀q : ∀ n, σ₀ * ∑ i, w n i ^ 2 ≤ s2 n := by
    intro n
    simp only [hs2, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (hvar n i) (sq_nonneg _)
  have hs2pos : ∀ᶠ n in atTop, 0 < s2 n := by
    filter_upwards [hsum] with n hn
    calc 0 < σ₀ * ∑ i, w n i ^ 2 := mul_pos hσ₀ hn
      _ ≤ s2 n := hσ₀q n
  set X : ℕ → ℕ → Ω → ℝ := stdArray w e' s with hX
  have hmeasX : ∀ n, ∀ k ∈ Finset.range n, Measurable (X n k) := by
    intro n k hk
    have hkn : k < n := Finset.mem_range.mp hk
    rw [hX, stdArray_eq_of_mem w e' s n k hkn]
    exact ((hmeas_e' n ⟨k, hkn⟩).const_mul _).div_const _
  have hmeanX : ∀ n, ∀ k ∈ Finset.range n, ∫ ω, X n k ω ∂μ = 0 := by
    intro n k hk
    have hkn : k < n := Finset.mem_range.mp hk
    rw [hX, stdArray_eq_of_mem w e' s n k hkn]
    have hE : ∫ ω, e' n ⟨k, hkn⟩ ω ∂μ = 0 := by
      rw [← integral_congr_ae (hae n ⟨k, hkn⟩)]
      exact hmean n ⟨k, hkn⟩
    have hform : (fun ω => w n ⟨k, hkn⟩ * e' n ⟨k, hkn⟩ ω / s n)
        = fun ω => (w n ⟨k, hkn⟩ / s n) * e' n ⟨k, hkn⟩ ω := by
      funext ω
      ring
    rw [hform, integral_const_mul, hE, mul_zero]
  have hint2X : ∀ n, ∀ k ∈ Finset.range n, Integrable (fun ω => (X n k ω) ^ 2) μ := by
    intro n k hk
    have hkn : k < n := Finset.mem_range.mp hk
    rw [hX, stdArray_eq_of_mem w e' s n k hkn]
    have hform : (fun ω => (w n ⟨k, hkn⟩ * e' n ⟨k, hkn⟩ ω / s n) ^ 2)
        = fun ω => (w n ⟨k, hkn⟩ / s n) ^ 2 * (e' n ⟨k, hkn⟩ ω) ^ 2 := by
      funext ω
      ring
    rw [hform]
    exact (hint_sq' n ⟨k, hkn⟩).const_mul _
  have hEX2 : ∀ n, ∀ (k : ℕ) (hkn : k < n),
      ∫ ω, (X n k ω) ^ 2 ∂μ
        = (w n ⟨k, hkn⟩ / s n) ^ 2 * variance (fun ω => Z n ω ⟨k, hkn⟩) μ := by
    intro n k hkn
    rw [hX, stdArray_eq_of_mem w e' s n k hkn]
    have hform : (fun ω => (w n ⟨k, hkn⟩ * e' n ⟨k, hkn⟩ ω / s n) ^ 2)
        = fun ω => (w n ⟨k, hkn⟩ / s n) ^ 2 * (e' n ⟨k, hkn⟩ ω) ^ 2 := by
      funext ω
      ring
    rw [hform, integral_const_mul]
    congr 1
    have hsq_ae : (fun ω => (Z n ω ⟨k, hkn⟩) ^ 2) =ᵐ[μ]
        fun ω => (e' n ⟨k, hkn⟩ ω) ^ 2 :=
      (hae n ⟨k, hkn⟩).fun_comp (fun x : ℝ => x ^ 2)
    have hvar_eq : variance (fun ω => Z n ω ⟨k, hkn⟩) μ
        = ∫ ω, (Z n ω ⟨k, hkn⟩) ^ 2 ∂μ := by
      rw [variance_eq_integral (haem n ⟨k, hkn⟩), hmean n ⟨k, hkn⟩]
      simp only [sub_zero]
    rw [hvar_eq, ← integral_congr_ae hsq_ae]
  have hindX : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) μ := by
    intro n
    have hY : iIndepFun (fun i : Fin n => fun ω => w n i * e' n i ω / s n) μ := by
      have h1 : iIndepFun (fun i : Fin n => e' n i) μ :=
        (iIndepFun_congr (fun i => hae n i)).mp (hindep n)
      have h2 := h1.comp (fun i x => w n i * x / s n) (fun i => by fun_prop)
      simpa [Function.comp_def] using h2
    have hfam : (Finset.range n).restrict (X n)
        = fun k : ↥(Finset.range n) => fun ω =>
          w n ⟨k.1, Finset.mem_range.mp k.2⟩ * e' n ⟨k.1, Finset.mem_range.mp k.2⟩ ω / s n := by
      funext k ω
      change X n ↑k ω = _
      rw [hX, stdArray_eq_of_mem w e' s n _ (Finset.mem_range.mp k.2)]
    have σbij : Function.Bijective
        (fun k : ↥(Finset.range n) => (⟨k.1, Finset.mem_range.mp k.2⟩ : Fin n)) := by
      constructor
      · intro a b hab
        have hab1 : a.1 = b.1 := congrArg Fin.val hab
        exact Subtype.ext hab1
      · intro i
        refine ⟨⟨i.1, Finset.mem_range.mpr i.2⟩, ?_⟩
        cases i with
        | mk val isLt => rfl
    rw [hfam]
    exact (iIndepFun_precomp_of_bijective σbij).mpr hY
  have hvarX : Tendsto (fun n => ∑ k ∈ Finset.range n, ∫ ω, (X n k ω) ^ 2 ∂μ)
      atTop (𝓝 ((1 : ℝ) ^ 2)) := by
    have hev : ∀ᶠ n in atTop,
        (∑ k ∈ Finset.range n, ∫ ω, (X n k ω) ^ 2 ∂μ) = 1 := by
      filter_upwards [hs2pos] with n hn
      have hs2eq : (s n) ^ 2 = s2 n := by
        simp only [hs]
        exact Real.sq_sqrt (le_of_lt hn)
      have hterm : ∀ i : Fin n, (w n i / s n) ^ 2 * variance (fun ω => Z n ω i) μ
          = w n i ^ 2 * variance (fun ω => Z n ω i) μ / s2 n := by
        intro i
        rw [div_pow, hs2eq]
        ring
      have hXsum : (∑ k ∈ Finset.range n, ∫ ω, (X n k ω) ^ 2 ∂μ)
          = ∑ i, (w n i / s n) ^ 2 * variance (fun ω => Z n ω i) μ :=
        (Finset.sum_range _).trans (Finset.sum_congr rfl fun i _ => hEX2 n i i.2)
      rw [hXsum]
      rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_div]
      have hsum_eq : (∑ i, w n i ^ 2 * variance (fun ω => Z n ω i) μ) = s2 n := by
        simp only [hs2]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hsum_eq]
      exact div_self (ne_of_gt hn)
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 ((1 : ℝ) ^ 2)) := by
      simp only [one_pow]
      exact tendsto_const_nhds
    exact Filter.Tendsto.congr' (hev.mono fun n hn => hn.symm) hconst
  have hLX : LindebergConditionTriangular X μ := by
    intro ε hε
    have hLnonneg : ∀ n, 0 ≤ ∑ k ∈ Finset.range n,
        ∫ ω, (X n k ω) ^ 2 * Set.indicator {ω' | ε < |X n k ω'|} 1 ω ∂μ := by
      intro n
      apply Finset.sum_nonneg
      intro k _
      apply integral_nonneg_of_ae
      filter_upwards with ω
      apply mul_nonneg (sq_nonneg _)
      by_cases hm : ω ∈ {ω' : Ω | ε < |X n k ω'|}
      · rw [Set.indicator_of_mem hm]
        exact zero_le_one
      · rw [Set.indicator_of_notMem hm]
    have hTk : ∀ n, ∀ (k : ℕ) (hkn : k < n),
        ∫ ω, (X n k ω) ^ 2 * Set.indicator {ω' | ε < |X n k ω'|} 1 ω ∂μ
          ≤ ε ^ (-η) * ((|w n ⟨k, hkn⟩| / s n) ^ (2 + η) * M) := by
      intro n k hkn
      have hk : k ∈ Finset.range n := Finset.mem_range.mpr hkn
      have hsn : 0 ≤ s n := by
        simp only [hs]
        exact Real.sqrt_nonneg _
      have hXk : X n k = fun ω => w n ⟨k, hkn⟩ * e' n ⟨k, hkn⟩ ω / s n := by
        rw [hX]
        exact stdArray_eq_of_mem w e' s n k hkn
      have hform : (fun ω => |X n k ω| ^ (2 + η))
          = fun ω => (|w n ⟨k, hkn⟩| / s n) ^ (2 + η) * |e' n ⟨k, hkn⟩ ω| ^ (2 + η) := by
        funext ω
        have hx : X n k ω = w n ⟨k, hkn⟩ * e' n ⟨k, hkn⟩ ω / s n := congrFun hXk ω
        have habs : |X n k ω| = (|w n ⟨k, hkn⟩| / s n) * |e' n ⟨k, hkn⟩ ω| := by
          rw [hx, abs_div, abs_mul, abs_of_nonneg hsn]
          ring
        rw [habs, Real.mul_rpow (div_nonneg (abs_nonneg _) hsn) (abs_nonneg _)]
      have hintXr : Integrable (fun ω => |X n k ω| ^ (2 + η)) μ := by
        rw [hform]
        exact (hint_rpow' n ⟨k, hkn⟩).const_mul _
      have htr := integral_truncation_le (X n k) (hmeasX n k hk) η ε hη hε
        (hint2X n k hk) hintXr
      have hE : ∫ ω, |X n k ω| ^ (2 + η) ∂μ
          = (|w n ⟨k, hkn⟩| / s n) ^ (2 + η) * ∫ ω, |e' n ⟨k, hkn⟩ ω| ^ (2 + η) ∂μ := by
        rw [hform, integral_const_mul]
      have hMle : ∫ ω, |e' n ⟨k, hkn⟩ ω| ^ (2 + η) ∂μ ≤ M := by
        have hae_rpow : (fun ω => |Z n ω ⟨k, hkn⟩| ^ (2 + η)) =ᵐ[μ]
            fun ω => |e' n ⟨k, hkn⟩ ω| ^ (2 + η) :=
          (hae n ⟨k, hkn⟩).fun_comp (fun x : ℝ => |x| ^ (2 + η))
        rw [← integral_congr_ae hae_rpow]
        exact hmom n ⟨k, hkn⟩
      rw [hE] at htr
      calc ∫ ω, (X n k ω) ^ 2 * Set.indicator {ω' | ε < |X n k ω'|} 1 ω ∂μ
          ≤ ε ^ (-η) * ((|w n ⟨k, hkn⟩| / s n) ^ (2 + η)
            * ∫ ω, |e' n ⟨k, hkn⟩ ω| ^ (2 + η) ∂μ) := htr
        _ ≤ ε ^ (-η) * ((|w n ⟨k, hkn⟩| / s n) ^ (2 + η) * M) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (le_of_lt hε) _)
          exact mul_le_mul_of_nonneg_left hMle
            (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hsn) _)
    set C0 : ℝ := ε ^ (-η) * M / σ₀ ^ ((2 + η) / 2) with hC0
    have hC0nn : 0 ≤ C0 := by
      simp only [hC0]
      apply div_nonneg _ (le_of_lt (Real.rpow_pos_of_pos hσ₀ _))
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt hε) _) hM
    have hbound : ∀ (n : ℕ) (ε' : ℝ), 0 < ε' → 0 < s2 n → 0 < ∑ i, w n i ^ 2 →
        (∀ i, w n i ^ 2 ≤ ε' * ∑ i', w n i' ^ 2) →
        (∑ k ∈ Finset.range n, ∫ ω, (X n k ω) ^ 2 * Set.indicator {ω' | ε < |X n k ω'|} 1 ω ∂μ)
          ≤ C0 * ε' ^ (η / 2) := by
      intro n ε' hε' hn2 hqn hle
      set q : ℝ := ∑ i, w n i ^ 2 with hq
      have hsn : 0 ≤ s n := by
        simp only [hs]
        exact Real.sqrt_nonneg _
      have hsnpos : (0 : ℝ) < s n := by
        simp only [hs]
        exact Real.sqrt_pos.mpr hn2
      have hTk2 : ∀ (k : ℕ) (hkn : k < n),
          ∫ ω, (X n k ω) ^ 2 * Set.indicator {ω' | ε < |X n k ω'|} 1 ω ∂μ
            ≤ (ε ^ (-η) * M / (s n) ^ (2 + η)) * |w n ⟨k, hkn⟩| ^ (2 + η) := by
        intro k hkn
        have h1 := hTk n k hkn
        rw [Real.div_rpow (abs_nonneg _) hsn (2 + η)] at h1
        calc ∫ ω, (X n k ω) ^ 2 * Set.indicator {ω' | ε < |X n k ω'|} 1 ω ∂μ
            ≤ ε ^ (-η) * ((|w n ⟨k, hkn⟩| ^ (2 + η) / (s n) ^ (2 + η)) * M) := h1
          _ = (ε ^ (-η) * M / (s n) ^ (2 + η)) * |w n ⟨k, hkn⟩| ^ (2 + η) := by ring
      have hsum_le : (∑ k ∈ Finset.range n,
            ∫ ω, (X n k ω) ^ 2 * Set.indicator {ω' | ε < |X n k ω'|} 1 ω ∂μ)
          ≤ (ε ^ (-η) * M / (s n) ^ (2 + η)) * ∑ i, |w n i| ^ (2 + η) := by
        have hle_sum : (∑ k ∈ Finset.range n,
              ∫ ω, (X n k ω) ^ 2 * Set.indicator {ω' | ε < |X n k ω'|} 1 ω ∂μ)
            ≤ ∑ k ∈ Finset.range n, (if h : k < n then
              (ε ^ (-η) * M / (s n) ^ (2 + η)) * |w n ⟨k, h⟩| ^ (2 + η) else 0) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [dite_eq_left (Finset.mem_range.mp hk)]
          exact hTk2 k (Finset.mem_range.mp hk)
        have heq : (∑ k ∈ Finset.range n, (if h : k < n then
              (ε ^ (-η) * M / (s n) ^ (2 + η)) * |w n ⟨k, h⟩| ^ (2 + η) else 0))
            = (ε ^ (-η) * M / (s n) ^ (2 + η)) * ∑ i, |w n i| ^ (2 + η) := by
          have h : (∑ k ∈ Finset.range n, (if h : k < n then
              (ε ^ (-η) * M / (s n) ^ (2 + η)) * |w n ⟨k, h⟩| ^ (2 + η) else 0))
              = ∑ i, (ε ^ (-η) * M / (s n) ^ (2 + η)) * |w n i| ^ (2 + η) :=
            (Finset.sum_range _).trans
              (Finset.sum_congr rfl fun i _ => dite_eq_left i.2)
          rw [h, Finset.mul_sum]
        exact hle_sum.trans_eq heq
      have hwsum : (∑ i, |w n i| ^ (2 + η)) ≤ (ε' * q) ^ (η / 2) * q := by
        have hper : ∀ i : Fin n, |w n i| ^ (2 + η) ≤ w n i ^ 2 * (ε' * q) ^ (η / 2) := by
          intro i
          have hqi : w n i ^ 2 ≤ ε' * q := by
            rw [hq]
            exact hle i
          exact abs_rpow_two_add_le hη hqi
        calc ∑ i, |w n i| ^ (2 + η) ≤ ∑ i, w n i ^ 2 * (ε' * q) ^ (η / 2) :=
              Finset.sum_le_sum fun i _ => hper i
          _ = (ε' * q) ^ (η / 2) * q := by
              rw [← Finset.sum_mul, ← hq]
              ring
      have hspow : (s n) ^ (2 + η) = (s2 n) ^ ((2 + η) / 2) := by
        have hsq : (s n) ^ 2 = s2 n := by
          simp only [hs]
          exact Real.sq_sqrt (le_of_lt hn2)
        have h2 : (2 : ℝ) * ((2 + η) / 2) = 2 + η := by ring
        calc (s n) ^ (2 + η) = (s n) ^ (2 * ((2 + η) / 2)) := by rw [h2]
          _ = ((s n) ^ (2 : ℝ)) ^ ((2 + η) / 2) := by rw [Real.rpow_mul hsn]
          _ = (s2 n) ^ ((2 + η) / 2) := by rw [Real.rpow_two, hsq]
      have hscale : (σ₀ * q) ^ ((2 + η) / 2) ≤ (s n) ^ (2 + η) := by
        rw [hspow]
        apply Real.rpow_le_rpow _ (hσ₀q n) _
        · exact mul_nonneg (le_of_lt hσ₀) (le_of_lt hqn)
        · positivity
      have hspos2 : (0 : ℝ) < (s n) ^ (2 + η) := Real.rpow_pos_of_pos hsnpos _
      have hσqpos : (0 : ℝ) < (σ₀ * q) ^ ((2 + η) / 2) :=
        Real.rpow_pos_of_pos (mul_pos hσ₀ hqn) _
      have hDnn : (0 : ℝ) ≤ ε ^ (-η) * M / (s n) ^ (2 + η) :=
        div_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hε) _) hM) (le_of_lt hspos2)
      have hWnn : (0 : ℝ) ≤ (ε' * q) ^ (η / 2) * q :=
        mul_nonneg (Real.rpow_nonneg (mul_nonneg (le_of_lt hε') (le_of_lt hqn)) _) (le_of_lt hqn)
      have hmain : (∑ k ∈ Finset.range n,
            ∫ ω, (X n k ω) ^ 2 * Set.indicator {ω' | ε < |X n k ω'|} 1 ω ∂μ)
          ≤ (ε ^ (-η) * M / (s n) ^ (2 + η)) * ((ε' * q) ^ (η / 2) * q) :=
        le_trans hsum_le (mul_le_mul_of_nonneg_left hwsum hDnn)
      have hmul1 : (ε' * q) ^ (η / 2) = ε' ^ (η / 2) * q ^ (η / 2) :=
        Real.mul_rpow (le_of_lt hε') (le_of_lt hqn)
      have hmul2 : (σ₀ * q) ^ ((2 + η) / 2) = σ₀ ^ ((2 + η) / 2) * q ^ ((2 + η) / 2) :=
        Real.mul_rpow (le_of_lt hσ₀) (le_of_lt hqn)
      have hqpow : q ^ (η / 2) * q = q ^ ((2 + η) / 2) := by
        calc q ^ (η / 2) * q = q ^ (η / 2) * q ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = q ^ (η / 2 + 1) := by rw [← Real.rpow_add hqn]
          _ = q ^ ((2 + η) / 2) := by rw [show η / 2 + 1 = (2 + η) / 2 by ring]
      have hQpos : (0 : ℝ) < q ^ ((2 + η) / 2) := Real.rpow_pos_of_pos hqn _
      have hBpos : (0 : ℝ) < σ₀ ^ ((2 + η) / 2) := Real.rpow_pos_of_pos hσ₀ _
      have hNnn : (0 : ℝ) ≤ ε ^ (-η) * M * (ε' ^ (η / 2) * q ^ ((2 + η) / 2)) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hε) _) hM)
          (mul_nonneg (Real.rpow_nonneg (le_of_lt hε') _) (le_of_lt hQpos))
      have hmono : (ε ^ (-η) * M * (ε' ^ (η / 2) * q ^ ((2 + η) / 2))) / (s n) ^ (2 + η)
          ≤ (ε ^ (-η) * M * (ε' ^ (η / 2) * q ^ ((2 + η) / 2))) / (σ₀ * q) ^ ((2 + η) / 2) := by
        have e1 : (ε ^ (-η) * M * (ε' ^ (η / 2) * q ^ ((2 + η) / 2))) / (s n) ^ (2 + η)
            = (ε ^ (-η) * M * (ε' ^ (η / 2) * q ^ ((2 + η) / 2))) * (1 / (s n) ^ (2 + η)) := by
          rw [div_eq_mul_inv, ← one_div]
        have e2 : (ε ^ (-η) * M * (ε' ^ (η / 2) * q ^ ((2 + η) / 2))) / (σ₀ * q) ^ ((2 + η) / 2)
            = (ε ^ (-η) * M * (ε' ^ (η / 2) * q ^ ((2 + η) / 2))) *
              (1 / (σ₀ * q) ^ ((2 + η) / 2)) := by
          rw [div_eq_mul_inv, ← one_div]
        rw [e1, e2]
        apply mul_le_mul_of_nonneg_left _ hNnn
        exact one_div_le_one_div_of_le hσqpos hscale
      have hcancel : (ε ^ (-η) * M * (ε' ^ (η / 2) * q ^ ((2 + η) / 2))) / (σ₀ * q) ^ ((2 + η) / 2)
          = C0 * ε' ^ (η / 2) := by
        rw [hmul2, hC0]
        field_simp
      have hrearr : (ε ^ (-η) * M / (s n) ^ (2 + η)) * ((ε' * q) ^ (η / 2) * q)
          = (ε ^ (-η) * M * (ε' ^ (η / 2) * q ^ ((2 + η) / 2))) / (s n) ^ (2 + η) := by
        rw [hmul1]
        have hqq : ε' ^ (η / 2) * q ^ (η / 2) * q = ε' ^ (η / 2) * q ^ ((2 + η) / 2) := by
          rw [mul_assoc, hqpow]
        calc (ε ^ (-η) * M / (s n) ^ (2 + η)) * (ε' ^ (η / 2) * q ^ (η / 2) * q)
            = (ε ^ (-η) * M * (ε' ^ (η / 2) * q ^ (η / 2) * q)) / (s n) ^ (2 + η) := by ring
          _ = (ε ^ (-η) * M * (ε' ^ (η / 2) * q ^ ((2 + η) / 2))) / (s n) ^ (2 + η) := by rw [hqq]
      calc (∑ k ∈ Finset.range n, ∫ ω, (X n k ω) ^ 2 * Set.indicator {ω' | ε < |X n k ω'|} 1 ω ∂μ)
          ≤ (ε ^ (-η) * M / (s n) ^ (2 + η)) * ((ε' * q) ^ (η / 2) * q) := hmain
        _ = (ε ^ (-η) * M * (ε' ^ (η / 2) * q ^ ((2 + η) / 2))) / (s n) ^ (2 + η) := hrearr
        _ ≤ (ε ^ (-η) * M * (ε' ^ (η / 2) * q ^ ((2 + η) / 2))) / (σ₀ * q) ^ ((2 + η) / 2) := hmono
        _ = C0 * ε' ^ (η / 2) := hcancel
    rw [Metric.tendsto_nhds]
    intro δ hδ
    set ε' : ℝ := (δ / (C0 + 1)) ^ (2 / η) with hε'
    have hC1 : (0 : ℝ) < C0 + 1 := by linarith [hC0nn]
    have hε'pos : 0 < ε' := by
      simp only [hε']
      exact Real.rpow_pos_of_pos (div_pos hδ hC1) _
    have hηne : η ≠ 0 := ne_of_gt hη
    have hpow : ε' ^ (η / 2) = δ / (C0 + 1) := by
      simp only [hε']
      rw [← Real.rpow_mul (le_of_lt (div_pos hδ hC1))]
      have hexp : 2 / η * (η / 2) = 1 := by field_simp
      rw [hexp, Real.rpow_one]
    have hCδ : C0 * ε' ^ (η / 2) < δ := by
      rw [hpow]
      have hfrac : C0 / (C0 + 1) < 1 := by
        rw [div_lt_one hC1]
        linarith
      calc C0 * (δ / (C0 + 1)) = δ * (C0 / (C0 + 1)) := by ring
        _ < δ * 1 := by
          apply mul_lt_mul_of_pos_left hfrac hδ
        _ = δ := mul_one δ
    filter_upwards [hs2pos, hsum, hlead ε' hε'pos] with n hn2 hqn hle
    have hLn := hbound n ε' hε'pos hn2 hqn hle
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hLnonneg n)]
    exact lt_of_le_of_lt hLn hCδ
  have hCLT := lindeberg_feller_clt_triangular (μ := μ) X hindX hmeasX hmeanX hint2X
    1 one_pos hvarX hLX
  have hproc : ∀ n, AEMeasurable
      (fun ω => (∑ i, w n i * Z n ω i) / s n) μ := by
    intro n
    apply AEMeasurable.div_const
    exact Finset.aemeasurable_fun_sum _ fun i _ => (haem n i).const_mul _
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hproc aemeasurable_id]
  intro f
  have hCf := hCLT f
  have hproc_eq : ∀ n, (fun ω => ∑ k ∈ Finset.range n, X n k ω)
      =ᵐ[μ] fun ω => (∑ i, w n i * Z n ω i) / s n := by
    intro n
    have h1 : ∀ ω, ∑ k ∈ Finset.range n, X n k ω = ∑ i, w n i * e' n i ω / s n := by
      intro ω
      refine (Finset.sum_range _).trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [hX]
      exact congrFun (stdArray_eq_of_mem w e' s n i i.2) ω
    have hfin : ∀ᶠ ω in ae μ, ∀ i : Fin n,
        w n i * e' n i ω / s n = w n i * Z n ω i / s n := by
      rw [ae_all_iff]
      intro i
      exact (hae n i).symm.mono (fun ω h => by rw [h])
    have h2 : (fun ω => ∑ i, w n i * e' n i ω / s n)
        =ᵐ[μ] fun ω => ∑ i, w n i * Z n ω i / s n := by
      filter_upwards [hfin] with ω hω
      exact Finset.sum_congr rfl fun i _ => hω i
    have h3 : (fun ω => ∑ i, w n i * Z n ω i / s n)
        = fun ω => (∑ i, w n i * Z n ω i) / s n := by
      funext ω
      rw [Finset.sum_div]
    have heq : (fun ω => ∑ k ∈ Finset.range n, X n k ω)
        = fun ω => ∑ i, w n i * e' n i ω / s n :=
      funext h1
    rw [heq, ← h3]
    exact h2
  have hmap : ∀ n, Measure.map (fun ω => ∑ k ∈ Finset.range n, X n k ω) μ
      = μ.map (fun ω => (∑ i, w n i * Z n ω i) / s n) :=
    fun n => Measure.map_congr (hproc_eq n)
  have hgauss : gaussianReal (0 : ℝ) (⟨(1 : ℝ) ^ 2, sq_nonneg (1 : ℝ)⟩ : NNReal)
      = gaussianReal 0 1 := by
    congr 1
    ext
    change (1 : ℝ) ^ 2 = 1
    norm_num
  simp only [hmap, hgauss] at hCf
  have hmap_int : ∀ n, (∫ x, f x ∂(μ.map
        (fun ω => (∑ i, w n i * Z n ω i) / s n)))
      = ∫ ω, f ((∑ i, w n i * Z n ω i) / s n) ∂μ := by
    intro n
    exact integral_map (hproc n) f.continuous.aestronglyMeasurable
  simp only [hmap_int] at hCf
  have hlim : (∫ ω, f (id ω) ∂(gaussianReal 0 1)) = ∫ x, f x ∂(gaussianReal 0 1) := rfl
  rw [hlim]
  exact hCf

/-- Every row of the least-squares matrix is nonzero when `Xᵀ * X` is invertible:
row `a` dots with column `a` of `X` to `1`. -/
private lemma ols_row_sq_sum_pos {m κ : Type*} [Fintype m] [DecidableEq m] [Fintype κ]
    [DecidableEq κ] (X : Matrix m κ ℝ) (hX : IsUnit (Xᵀ * X)) (a : κ) :
    0 < ∑ i, olsMatrix X a i ^ 2 := by
  by_contra h
  push Not at h
  have h0 : ∑ i, olsMatrix X a i ^ 2 = 0 :=
    le_antisymm h (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hall : ∀ i, olsMatrix X a i = 0 := by
    have hmem := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg (olsMatrix X a i))).mp h0
    intro i
    exact sq_eq_zero_iff.mp (hmem i (Finset.mem_univ i))
  have hBX := olsMatrix_mul_self (X := X) hX
  have hkk := congrFun (congrFun hBX a) a
  rw [Matrix.mul_apply] at hkk
  simp only [hall, zero_mul, Finset.sum_const_zero, Matrix.one_apply_eq] at hkk
  exact zero_ne_one hkk

/-- The off-intercept rows of the least-squares matrix sum to zero: since column `k₀`
is the intercept, `(B * X) k k₀ = ∑ i, B k i = 0` for `k ≠ k₀`. -/
private lemma ols_row_sum_eq_zero {m κ : Type*} [Fintype m] [DecidableEq m] [Fintype κ]
    [DecidableEq κ] (X : Matrix m κ ℝ) (hX : IsUnit (Xᵀ * X)) (k₀ : κ)
    (hk₀ : ∀ i, X i k₀ = 1) (k : κ) (hk : k ≠ k₀) :
    ∑ i, olsMatrix X k i = 0 := by
  have hBX := olsMatrix_mul_self (X := X) hX
  have hkk0 := congrFun (congrFun hBX k) k₀
  rw [Matrix.mul_apply] at hkk0
  simp only [hk₀, mul_one] at hkk0
  rw [Matrix.one_apply_ne hk] at hkk0
  exact hkk0

/-- If column `k₀` of every `X n` is the intercept (`X n i k₀ = 1`), `(X n)ᵀ * X n` is
invertible and `k ≠ k₀`, the preliminary slope estimator from the sample-centered log counts
minus `b j k + δ_{n,k}` equals `∑ i, (B_n)_{ki} e_{n,ij}`. Centering the errors does not change
this sum, because the slope weights sum to zero. -/
private lemma prelimBeta_sub_eq_weighted_sum
    {κ τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype τ]
    {Ω : Type*}
    (X : (n : ℕ) → Matrix (Fin n) κ ℝ) (k₀ : κ)
    (s : (n : ℕ) → Fin n → ℝ) (c : τ → ℝ) (b : τ → κ → ℝ)
    (e : (n : ℕ) → Ω → Fin n → τ → ℝ)
    (j : τ) (k : κ) (hk : k ≠ k₀) (hk₀ : ∀ n i, X n i k₀ = 1)
    (n : ℕ) (hXn : IsUnit ((X n)ᵀ * X n)) (ω : Ω) :
    prelimBeta (X n) (sampleCenter (logCount (X n) (s n) c b (e n ω))) j k -
        (b j k + commonShift (X n) (meanCenter (s n)) k)
      = ∑ i, olsMatrix (X n) k i * e n ω i j := by
  have hy : ∀ i j', sampleCenter (logCount (X n) (s n) c b (e n ω)) i j'
      = meanCenter (s n) i + ((X n) *ᵥ centeredCoef (X n) k₀ b j') i
        + sampleCenter (e n ω) i j' :=
    fun i j' => sampleCenter_logCount (X n) (hk₀ n) (s n) c b (e n ω) i j'
  have hyj : (fun i => sampleCenter (logCount (X n) (s n) c b (e n ω)) i j)
      = (X n) *ᵥ centeredCoef (X n) k₀ b j
        + (meanCenter (s n) + fun i => sampleCenter (e n ω) i j) := by
    funext i
    simp only [Pi.add_apply]
    rw [hy]
    ring
  have hPB : prelimBeta (X n) (sampleCenter (logCount (X n) (s n) c b (e n ω))) j
      = centeredCoef (X n) k₀ b j
        + olsMatrix (X n) *ᵥ (meanCenter (s n) + fun i => sampleCenter (e n ω) i j) := by
    rw [prelimBeta_eq_olsEstimator hXn, hyj]
    exact olsEstimator_add hXn _ _
  have hkB : (olsMatrix (X n) *ᵥ (meanCenter (s n) + fun i => sampleCenter (e n ω) i j)) k
      = commonShift (X n) (meanCenter (s n)) k
        + (olsMatrix (X n) *ᵥ fun i => sampleCenter (e n ω) i j) k := by
    rw [Matrix.mulVec_add]
    rfl
  have hnum : prelimBeta (X n) (sampleCenter (logCount (X n) (s n) c b (e n ω))) j k -
        (b j k + commonShift (X n) (meanCenter (s n)) k)
      = (olsMatrix (X n) *ᵥ fun i => sampleCenter (e n ω) i j) k := by
    rw [hPB]
    simp only [Pi.add_apply, centeredCoef_of_ne (X n) hk b j, hkB]
    ring
  have hsum0 : ∑ i, olsMatrix (X n) k i = 0 :=
    ols_row_sum_eq_zero (X n) hXn k₀ (hk₀ n) k hk
  have hBe : (olsMatrix (X n) *ᵥ fun i => sampleCenter (e n ω) i j) k
      = ∑ i, olsMatrix (X n) k i * e n ω i j := by
    have hε : ∀ i, sampleCenter (e n ω) i j = e n ω i j - 𝔼 i', e n ω i' j := by
      intro i
      exact meanCenter_apply _ i
    simp only [Matrix.mulVec, dotProduct, hε, mul_sub, Finset.sum_sub_distrib]
    have h0 : (∑ i, olsMatrix (X n) k i * 𝔼 i', e n ω i' j) = 0 := by
      rw [← Finset.sum_mul, hsum0, zero_mul]
    rw [h0, sub_zero]
  rw [hnum]
  exact hBe

/-- The studentized preliminary slope estimator equals the standardized weighted error
sum pointwise: for invertible designs by the slope identity and `sandwich_apply_self`,
otherwise the sandwich entry and the weights vanish, so both denominators are `√0 = 0`,
and both sides are `0` by division by zero. -/
private lemma process_eq
    {κ τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype τ]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Matrix (Fin n) κ ℝ) (k₀ : κ)
    (hk₀ : ∀ n i, X n i k₀ = 1)
    (s : (n : ℕ) → Fin n → ℝ) (c : τ → ℝ) (b : τ → κ → ℝ)
    (e : (n : ℕ) → Ω → Fin n → τ → ℝ)
    (j : τ) (k : κ) (hk : k ≠ k₀) (n : ℕ) (ω : Ω) :
    (prelimBeta (X n) (sampleCenter (logCount (X n) (s n) c b (e n ω))) j k -
          (b j k + commonShift (X n) (meanCenter (s n)) k)) /
        Real.sqrt (sandwich (X n) (fun i => variance (fun ω => e n ω i j) μ) k k)
      = ((∑ i, olsMatrix (X n) k i * e n ω i j) /
        Real.sqrt (∑ i, variance (fun ω => e n ω i j) μ * olsMatrix (X n) k i ^ 2)) := by
  by_cases hXn : IsUnit ((X n)ᵀ * X n)
  · rw [prelimBeta_sub_eq_weighted_sum X k₀ s c b e j k hk hk₀ n hXn ω,
      sandwich_apply_self]
  · have hdet : ¬ IsUnit ((X n)ᵀ * X n).det := by
      intro hcon
      exact hXn ((Matrix.isUnit_iff_isUnit_det _).mpr hcon)
    have hinv0 : ((X n)ᵀ * X n)⁻¹ = 0 :=
      Matrix.nonsing_inv_apply_not_isUnit _ hdet
    have hB0 : olsMatrix (X n) = 0 := by
      rw [olsMatrix_eq, hinv0, Matrix.zero_mul]
    have hPB0 : prelimBeta (X n) (sampleCenter (logCount (X n) (s n) c b (e n ω))) j k = 0 := by
      simp only [prelimBeta, betaStep, olsEstimator, hB0, Matrix.zero_mulVec, Pi.zero_apply]
    have hCS0 : commonShift (X n) (meanCenter (s n)) k = 0 := by
      simp only [commonShift, hB0, Matrix.zero_mulVec, Pi.zero_apply]
    have hSW0 : sandwich (X n) (fun i => variance (fun ω => e n ω i j) μ) k k = 0 := by
      simp only [sandwich, hinv0, Matrix.zero_mul, Matrix.zero_apply]
    have hw0 : ∀ i, olsMatrix (X n) k i = 0 := fun i => congrFun (congrFun hB0 k) i
    rw [hPB0, hCS0, hSW0]
    simp only [hw0]
    simp

/-- **Asymptotic normality of a preliminary slope estimator.** Let $\mu$ be a probability
measure. For each sample size $n$ let $X_n$ be an $n\times p$ design matrix whose column $k_0$ is
the intercept ($x_{n,ik_0}=1$), with $X_n^{\mathsf T}X_n$ invertible for all large $n$, and write
$B_n=(X_n^{\mathsf T}X_n)^{-1}X_n^{\mathsf T}$. Let the log observed counts be

$$o_{n,ij}=s_{n,i}+c_j+b_j^{\mathsf T}x_{n,i}+e_{n,ij},$$

with log sampling fractions $s_{n,i}$, fixed log efficiencies $c_j$ and fixed coefficients $b_j$.
Fix a taxon $j$ and a covariate $k\ne k_0$, and suppose:

* for every $n$ the errors $e_{n,1j},\dots,e_{n,nj}$ are independent with $\mathbb E(e_{n,ij})=0$;
  errors of different taxa may be dependent;
* for some $\eta>0$ the errors have finite moments of order $2+\eta$, with
  $\mathbb E|e_{n,ij}|^{2+\eta}\le M$ for one constant $M$;
* their variances $\sigma^2_{n,ij}=\operatorname{Var}(e_{n,ij})$ satisfy
  $\sigma^2_{n,ij}\ge\sigma_0$ for one constant $\sigma_0>0$;
* no sample dominates the slope: for every $\varepsilon>0$, for all large $n$,
  $(B_n)_{ki}^2\le\varepsilon\sum_{i'}(B_n)_{ki'}^2$ for every sample $i$.

Let $\beta_{jk}^*$ be the preliminary estimator from the sample-centered log counts,
$\delta_n=(X_n^{\mathsf T}X_n)^{-1}X_n^{\mathsf T}(s_n-\bar s_n)$ the common shift, and

$$\Sigma_{n,j}=(X_n^{\mathsf T}X_n)^{-1}
\Bigl(\sum_i\sigma^2_{n,ij}\,x_{n,i}x_{n,i}^{\mathsf T}\Bigr)(X_n^{\mathsf T}X_n)^{-1}$$

the sandwich matrix. Then, as $n\to\infty$ with the taxa fixed,

$$\frac{\beta_{jk}^*-(b_{jk}+\delta_{n,k})}{\sqrt{(\Sigma_{n,j})_{kk}}}\to N(0,1)
\quad\text{in distribution}.$$

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, equations (8) and (9), for one slope
coordinate; the source's unstated regularity conditions are replaced by the explicit
hypotheses of this statement, and the limit in equation (9) by the sandwich matrix at each
sample size. -/
public theorem tendstoInDistribution_prelimBeta_slope {κ τ : Type*} [Fintype κ]
    [DecidableEq κ] [Fintype τ] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : (n : ℕ) → Matrix (Fin n) κ ℝ) (k₀ : κ)
    (hk₀ : ∀ n i, X n i k₀ = 1) (hX : ∀ᶠ n in atTop, IsUnit ((X n)ᵀ * X n))
    (s : (n : ℕ) → Fin n → ℝ) (c : τ → ℝ) (b : τ → κ → ℝ) (e : (n : ℕ) → Ω → Fin n → τ → ℝ)
    (j : τ) (k : κ) (hk : k ≠ k₀) (hindep : ∀ n, iIndepFun (fun i ω => e n ω i j) μ)
    (hmean : ∀ n i, ∫ ω, e n ω i j ∂μ = 0) (η : ℝ) (hη : 0 < η)
    (hLp : ∀ n i, MemLp (fun ω => e n ω i j) (ENNReal.ofReal (2 + η)) μ)
    (M : ℝ) (hmom : ∀ n i, ∫ ω, |e n ω i j| ^ (2 + η) ∂μ ≤ M)
    (σ₀ : ℝ) (hσ₀ : 0 < σ₀) (hvar : ∀ n i, σ₀ ≤ variance (fun ω => e n ω i j) μ)
    (hlead : ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ i, olsMatrix (X n) k i ^ 2 ≤ ε * ∑ i', olsMatrix (X n) k i' ^ 2) :
    TendstoInDistribution
      (fun n ω => (prelimBeta (X n) (sampleCenter (logCount (X n) (s n) c b (e n ω))) j k -
          (b j k + commonShift (X n) (meanCenter (s n)) k)) /
        Real.sqrt (sandwich (X n) (fun i => variance (fun ω => e n ω i j) μ) k k))
      atTop id (fun _ => μ) (gaussianReal 0 1)
    := by
  have hsum : ∀ᶠ n in atTop, 0 < ∑ i, olsMatrix (X n) k i ^ 2 := by
    filter_upwards [hX] with n hn
    exact ols_row_sq_sum_pos (X n) hn k
  have hhelper := tendstoInDistribution_standardized_sum
    (fun n i => olsMatrix (X n) k i) (fun n ω i => e n ω i j)
    hindep hmean η hη hLp M hmom σ₀ hσ₀ hvar hsum hlead
  exact TendstoInDistribution.congr
    (fun n => Eventually.of_forall fun ω => (process_eq X k₀ hk₀ s c b e j k hk n ω).symm)
    (Eventually.of_forall fun _ => rfl) hhelper

end Domains.Biology.Omics.PreliminaryLogLinearBiasTendstoInDistributionPrelimBetaSlope
