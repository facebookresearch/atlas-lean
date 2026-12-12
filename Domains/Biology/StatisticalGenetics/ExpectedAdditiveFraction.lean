/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.FisherDecomposition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Expected additive fraction at a locus with dominance

A biallelic locus with genotypic values `a`, `d`, `-a` and Hardy–Weinberg proportions has
additive variance `V_A(p) = 2p(1-p)[a + d(1-2p)]²` and dominance variance
`V_D(p) = 4p²(1-p)²d²` (`addVar_biallelic`, `domVar_biallelic`). Averaging over a distribution
of the allele frequency `p` gives the expected additive fraction `η² = 𝔼V_A / 𝔼V_G`.

* `uniformExpectation`: expectation under the uniform distribution on `[0, 1]`.
* `neutralCutoff`, `neutralNormalizer`, `neutralDensity`, `neutralExpectation`: the truncated
  neutral U-shaped distribution.
* `expectedAdditiveFraction`, `additiveFraction`: ratio of expected variances, pointwise ratio.
* `expectedAdditiveFraction_eq`: the uniform expectations `a²/3 + d²/15` and `2d²/15`, the
  neutral asymptotics, and the complete-dominance and overdominance limits.

## References

* W. G. Hill, M. E. Goddard and P. M. Visscher, "Data and theory point to mainly additive
  genetic variance for complex traits", PLoS Genetics 4 (2008), e1000008, Theory ("Single Locus
  with Arbitrary Dominance") and Results, https://doi.org/10.1371/journal.pgen.1000008.
-/

@[expose] public section

namespace WantedExt.Biology.ExpectedAdditiveFractionWanted

open Filter MeasureTheory
open MathlibExt.Biology.StatisticalGenetics.FisherDecomposition
open scoped Topology

/-- Expectation under the uniform allele-frequency distribution on `[0, 1]`. -/
noncomputable def uniformExpectation (v : ℝ → ℝ) : ℝ :=
  ∫ p in (0 : ℝ)..1, v p

/-- Lower allele-frequency cutoff `ε = 1/(2N)` for a population of `N` diploid individuals. -/
noncomputable def neutralCutoff (N : ℕ) : ℝ := 1 / (2 * (N : ℝ))

/-- Exact normalizer `K = log ((1 - ε) / ε)`, where `ε = 1 / (2N)`. -/
noncomputable def neutralNormalizer (N : ℕ) : ℝ :=
  Real.log ((1 - neutralCutoff N) / neutralCutoff N)

/-- Normalized neutral density `1/(2K p(1-p))` on `[ε, 1 - ε]`, where `ε = 1/(2N)` and `K` is the
neutral normalizer; this interval is nondegenerate when `1 < N`. -/
noncomputable def neutralDensity (N : ℕ) (p : ℝ) : ℝ :=
  1 / (2 * neutralNormalizer N * p * (1 - p))

/-- Expectation under the truncated neutral allele-frequency distribution, for `1 < N`. -/
noncomputable def neutralExpectation (N : ℕ) (v : ℝ → ℝ) : ℝ :=
  ∫ p in neutralCutoff N..(1 - neutralCutoff N), v p * neutralDensity N p

/-- Ratio of expected additive and total genetic variances for the same averaging operator. -/
noncomputable def expectedAdditiveFraction (E : (ℝ → ℝ) → ℝ) (a d : ℝ) : ℝ :=
  E (fun p => addVar (biallelicFreq p) (biallelicValue a d)) /
    E (fun p => genVar (biallelicFreq p) (biallelicValue a d))

/-- Additive fraction of the genetic variance at one allele frequency. -/
noncomputable def additiveFraction (a d p : ℝ) : ℝ :=
  addVar (biallelicFreq p) (biallelicValue a d) /
    genVar (biallelicFreq p) (biallelicValue a d)

/-- Integral of `p ^ 2` over `[0, 1]`. -/
private theorem integral_basis_sq : ∫ p in (0 : ℝ)..1, p ^ 2 = 1 / 3 := by
  rw [integral_pow]
  norm_num

/-- Integral of `p ^ 3` over `[0, 1]`. -/
private theorem integral_basis_cube : ∫ p in (0 : ℝ)..1, p ^ 3 = 1 / 4 := by
  rw [integral_pow]
  norm_num

/-- Integral of `p ^ 4` over `[0, 1]`. -/
private theorem integral_basis_fourth : ∫ p in (0 : ℝ)..1, p ^ 4 = 1 / 5 := by
  rw [integral_pow]
  norm_num

/-- Integral of a quartic polynomial over `[0, 1]`, term by term. -/
private theorem integral_poly01 (e0 e1 e2 e3 e4 : ℝ) :
    ∫ p in (0 : ℝ)..1, (e0 + (e1 * p + (e2 * p ^ 2 + (e3 * p ^ 3 + e4 * p ^ 4)))) =
      e0 + e1 / 2 + e2 / 3 + e3 / 4 + e4 / 5 := by
  have h0 : IntervalIntegrable (fun _ : ℝ => e0) volume (0 : ℝ) 1 :=
    continuous_const.intervalIntegrable _ _
  have h1 : IntervalIntegrable (fun p : ℝ => e1 * p) volume (0 : ℝ) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun p : ℝ => e2 * p ^ 2) volume (0 : ℝ) 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun p : ℝ => e3 * p ^ 3) volume (0 : ℝ) 1 :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
  have h4 : IntervalIntegrable (fun p : ℝ => e4 * p ^ 4) volume (0 : ℝ) 1 :=
    (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
  have e : (fun p : ℝ => e0 + (e1 * p + (e2 * p ^ 2 + (e3 * p ^ 3 + e4 * p ^ 4)))) =
      fun x => (fun _ : ℝ => e0) x +
        (fun p => e1 * p + (e2 * p ^ 2 + (e3 * p ^ 3 + e4 * p ^ 4))) x := rfl
  have s1 := intervalIntegral.integral_add h0 (h1.add (h2.add (h3.add h4)))
  have s2 := intervalIntegral.integral_add h1 (h2.add (h3.add h4))
  have s3 := intervalIntegral.integral_add h2 (h3.add h4)
  have s4 := intervalIntegral.integral_add h3 h4
  have he1 : (∫ x in (0 : ℝ)..1, e1 * x) = e1 / 2 := by
    have hcm : (∫ x in (0 : ℝ)..1, e1 * x) = e1 * ∫ x in (0 : ℝ)..1, x :=
      intervalIntegral.integral_const_mul e1 (fun x : ℝ => x)
    have hbx : (∫ x in (0 : ℝ)..1, x) = 1 / 2 := by
      rw [integral_id]
      norm_num
    rw [hcm, hbx]
    ring
  simp only [e, s1, s2, s3, s4, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, he1, integral_basis_sq, integral_basis_cube,
    integral_basis_fourth, sub_zero, one_smul]
  ring

/-- Allele frequencies at a biallelic locus sum to one. -/
private theorem biallelicFreq_sum (p : ℝ) : ∑ i, biallelicFreq p i = 1 := by
  have h1 : biallelicFreq p true = p := by simp [biallelicFreq]
  have h2 : biallelicFreq p false = 1 - p := by simp [biallelicFreq]
  rw [Fintype.sum_bool, h1, h2]
  ring

/-- Genotypic values at a biallelic locus are symmetric in the two genes. -/
private theorem biallelicValue_symm (a d : ℝ) (b c : Bool) :
    biallelicValue a d b c = biallelicValue a d c b := by
  cases b <;> cases c <;> simp [biallelicValue]

/-- Fisher's decomposition at a biallelic locus: `V_G = V_A + V_D` pointwise. -/
private theorem genVar_biallelic (p a d : ℝ) :
    genVar (biallelicFreq p) (biallelicValue a d) =
      addVar (biallelicFreq p) (biallelicValue a d) +
        domVar (biallelicFreq p) (biallelicValue a d) :=
  genVar_eq_addVar_add_domVar (biallelicFreq_sum p) (biallelicValue_symm a d)

/-- The additive variance as a function of `p` is continuous. -/
private theorem addVar_biallelic_continuous (a d : ℝ) :
    Continuous fun p => addVar (biallelicFreq p) (biallelicValue a d) := by
  have hfun : (fun p : ℝ => addVar (biallelicFreq p) (biallelicValue a d)) =
      (fun p => 2 * p * (1 - p) * (a + d * (1 - p - p)) ^ 2) :=
    funext fun p => addVar_biallelic p a d
  rw [hfun]
  continuity

/-- The dominance variance as a function of `p` is continuous. -/
private theorem domVar_biallelic_continuous (a d : ℝ) :
    Continuous fun p => domVar (biallelicFreq p) (biallelicValue a d) := by
  have hfun : (fun p : ℝ => domVar (biallelicFreq p) (biallelicValue a d)) =
      (fun p => (2 * p * (1 - p) * d) ^ 2) :=
    funext fun p => domVar_biallelic p a d
  rw [hfun]
  continuity

/-- Uniform expectation of `V_G` is the sum of the uniform expectations. -/
private theorem uniformExpectation_genVar_add (a d : ℝ) :
    uniformExpectation (fun p => genVar (biallelicFreq p) (biallelicValue a d)) =
      uniformExpectation (fun p => addVar (biallelicFreq p) (biallelicValue a d)) +
        uniformExpectation (fun p => domVar (biallelicFreq p) (biallelicValue a d)) := by
  have hpt : ∀ p : ℝ, genVar (biallelicFreq p) (biallelicValue a d) =
      addVar (biallelicFreq p) (biallelicValue a d) +
        domVar (biallelicFreq p) (biallelicValue a d) :=
    fun p => genVar_biallelic p a d
  have hAV : IntervalIntegrable (fun p => addVar (biallelicFreq p) (biallelicValue a d))
      volume (0 : ℝ) 1 :=
    (addVar_biallelic_continuous a d).intervalIntegrable _ _
  have hDV : IntervalIntegrable (fun p => domVar (biallelicFreq p) (biallelicValue a d))
      volume (0 : ℝ) 1 :=
    (domVar_biallelic_continuous a d).intervalIntegrable _ _
  have hadd := intervalIntegral.integral_add hAV hDV
  simp only [uniformExpectation, hpt, hadd]

/-- The neutral cutoff is positive for `N ≠ 0`. -/
private theorem neutralCutoff_pos {N : ℕ} (hN : N ≠ 0) : 0 < neutralCutoff N := by
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  simp only [neutralCutoff]
  exact one_div_pos.mpr (mul_pos two_pos hNp)

/-- The neutral cutoff is below `1 / 2` for `1 < N`. -/
private theorem neutralCutoff_lt_half {N : ℕ} (hN : 1 < N) :
    neutralCutoff N < 1 / 2 := by
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h2N : (0 : ℝ) < 2 * (N : ℝ) := mul_pos two_pos hNp
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  simp only [neutralCutoff]
  rw [div_lt_iff₀ h2N]
  linarith

/-- For `N ≠ 0`, the normalizer argument `(1 - ε) / ε` equals `2N - 1`. -/
private theorem neutralCutoff_ratio {N : ℕ} (hN : N ≠ 0) :
    (1 - neutralCutoff N) / neutralCutoff N = 2 * (N : ℝ) - 1 := by
  have hNc : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h2N : (2 : ℝ) * (N : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hNc
  have e1 : (1 : ℝ) - 1 / (2 * (N : ℝ)) = (2 * (N : ℝ) - 1) / (2 * (N : ℝ)) := by
    rw [sub_div, div_self h2N]
  have hY : (1 : ℝ) / (2 * (N : ℝ)) ≠ 0 := div_ne_zero one_ne_zero h2N
  simp only [neutralCutoff]
  rw [e1, div_eq_iff hY, mul_one_div]

/-- The neutral normalizer is positive for `1 < N`. -/
private theorem neutralNormalizer_pos {N : ℕ} (hN : 1 < N) :
    0 < neutralNormalizer N := by
  have hN0 : N ≠ 0 := by omega
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hratio := neutralCutoff_ratio hN0
  simp only [neutralNormalizer]
  rw [hratio]
  exact Real.log_pos (by linarith)

/-- The neutral cutoff tends to zero. -/
private theorem tendsto_neutralCutoff_zero : Tendsto neutralCutoff atTop (𝓝 0) := by
  have h2N : Tendsto (fun N : ℕ => 2 * (N : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => (2 * (N : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp h2N
  have hEq : (fun N : ℕ => (2 * (N : ℝ))⁻¹) = neutralCutoff := by
    funext N
    simp only [neutralCutoff, one_div]
  simpa only [hEq] using hinv

/-- The neutral density is continuous on its interval for `1 < N`. -/
private theorem neutralDensity_continuousOn {N : ℕ} (hN : 1 < N) :
    ContinuousOn (neutralDensity N)
      (Set.uIcc (neutralCutoff N) (1 - neutralCutoff N)) := by
  have hεpos : 0 < neutralCutoff N := neutralCutoff_pos (by omega : N ≠ 0)
  have hεhalf : neutralCutoff N < 1 / 2 := neutralCutoff_lt_half hN
  have hKpos : 0 < neutralNormalizer N := neutralNormalizer_pos hN
  have hle : neutralCutoff N ≤ 1 - neutralCutoff N := by linarith
  rw [Set.uIcc_of_le hle]
  have hdenom : ContinuousOn (fun p : ℝ => 2 * neutralNormalizer N * p * (1 - p))
      (Set.Icc (neutralCutoff N) (1 - neutralCutoff N)) := by
    have hcont : Continuous fun p : ℝ => 2 * neutralNormalizer N * p * (1 - p) := by
      continuity
    exact hcont.continuousOn
  have hne : ∀ p ∈ Set.Icc (neutralCutoff N) (1 - neutralCutoff N),
      2 * neutralNormalizer N * p * (1 - p) ≠ 0 := by
    intro p hp
    have hp0 : (0 : ℝ) < p := lt_of_lt_of_le hεpos hp.1
    have hp1 : (0 : ℝ) < 1 - p := by linarith [hp.2, hεpos]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt hKpos))
      (ne_of_gt hp0)) (ne_of_gt hp1)
  exact ContinuousOn.div continuousOn_const hdenom hne

/-- Neutral expectation of `V_G` is the sum of the neutral expectations, for `1 < N`. -/
private theorem neutralExpectation_genVar_add {N : ℕ} (hN : 1 < N) (a d : ℝ) :
    neutralExpectation N (fun p => genVar (biallelicFreq p) (biallelicValue a d)) =
      neutralExpectation N (fun p => addVar (biallelicFreq p) (biallelicValue a d)) +
        neutralExpectation N (fun p => domVar (biallelicFreq p) (biallelicValue a d)) := by
  have hpt : ∀ p : ℝ, genVar (biallelicFreq p) (biallelicValue a d) *
        neutralDensity N p =
      addVar (biallelicFreq p) (biallelicValue a d) * neutralDensity N p +
        domVar (biallelicFreq p) (biallelicValue a d) * neutralDensity N p := by
    intro p
    rw [genVar_biallelic p a d]
    ring
  have hdens := neutralDensity_continuousOn hN
  have hAV : IntervalIntegrable
      (fun p => addVar (biallelicFreq p) (biallelicValue a d) * neutralDensity N p)
      volume (neutralCutoff N) (1 - neutralCutoff N) :=
    ((addVar_biallelic_continuous a d).continuousOn.mul hdens).intervalIntegrable
  have hDV : IntervalIntegrable
      (fun p => domVar (biallelicFreq p) (biallelicValue a d) * neutralDensity N p)
      volume (neutralCutoff N) (1 - neutralCutoff N) :=
    ((domVar_biallelic_continuous a d).continuousOn.mul hdens).intervalIntegrable
  have hadd := intervalIntegral.integral_add hAV hDV
  simp only [neutralExpectation, hpt, hadd]

/-- For a continuous `g` bounded by `C` on `[0, 1]`, integrals over `[ε_N, 1 - ε_N]` tend to the
integral over `[0, 1]`. -/
private theorem tendsto_neutral_integral {g : ℝ → ℝ} {C : ℝ} (hg : Continuous g)
    (hC : ∀ p ∈ Set.Icc (0 : ℝ) 1, ‖g p‖ ≤ C) :
    Tendsto (fun N : ℕ => ∫ p in neutralCutoff N..(1 - neutralCutoff N), g p) atTop
      (𝓝 (∫ p in (0 : ℝ)..1, g p)) := by
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖(∫ p in neutralCutoff N..(1 - neutralCutoff N), g p) - ∫ p in (0 : ℝ)..1, g p‖ ≤
        2 * C * neutralCutoff N := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN1 : 1 < N := by omega
    have hεpos : 0 < neutralCutoff N := neutralCutoff_pos (by omega : N ≠ 0)
    have hεhalf : neutralCutoff N < 1 / 2 := neutralCutoff_lt_half hN1
    have hε0 : (0 : ℝ) ≤ neutralCutoff N := le_of_lt hεpos
    have hε1 : neutralCutoff N ≤ 1 := by linarith
    have hle : neutralCutoff N ≤ 1 - neutralCutoff N := by linarith
    have h1ε : (0 : ℝ) ≤ 1 - neutralCutoff N := by linarith
    have h1ε1 : 1 - neutralCutoff N ≤ 1 := by linarith
    have h01 : IntervalIntegrable g volume (0 : ℝ) (neutralCutoff N) :=
      hg.intervalIntegrable _ _
    have h12 : IntervalIntegrable g volume (neutralCutoff N) (1 - neutralCutoff N) :=
      hg.intervalIntegrable _ _
    have h02 : IntervalIntegrable g volume (0 : ℝ) (1 - neutralCutoff N) :=
      hg.intervalIntegrable _ _
    have h23 : IntervalIntegrable g volume (1 - neutralCutoff N) 1 :=
      hg.intervalIntegrable _ _
    have e1 := intervalIntegral.integral_add_adjacent_intervals h01 h12
    have e2 := intervalIntegral.integral_add_adjacent_intervals h02 h23
    have hdiff : (∫ p in neutralCutoff N..(1 - neutralCutoff N), g p) -
          ∫ p in (0 : ℝ)..1, g p =
        -((∫ p in (0 : ℝ)..neutralCutoff N, g p) +
          ∫ p in (1 - neutralCutoff N)..1, g p) := by
      linarith
    have b1 : ‖∫ p in (0 : ℝ)..neutralCutoff N, g p‖ ≤ C * |neutralCutoff N - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro p hp
      have hIoc : p ∈ Set.Ioc (0 : ℝ) (neutralCutoff N) := by
        simpa only [Set.uIoc_of_le hε0] using hp
      exact hC p ⟨hIoc.1.le, le_trans hIoc.2 hε1⟩
    have b2 : ‖∫ p in (1 - neutralCutoff N)..1, g p‖ ≤
        C * |1 - (1 - neutralCutoff N)| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro p hp
      have hIoc : p ∈ Set.Ioc (1 - neutralCutoff N) 1 := by
        simpa only [Set.uIoc_of_le h1ε1] using hp
      exact hC p ⟨le_trans h1ε hIoc.1.le, hIoc.2⟩
    rw [hdiff, norm_neg]
    calc ‖(∫ p in (0 : ℝ)..neutralCutoff N, g p) +
          ∫ p in (1 - neutralCutoff N)..1, g p‖
        ≤ ‖∫ p in (0 : ℝ)..neutralCutoff N, g p‖ +
          ‖∫ p in (1 - neutralCutoff N)..1, g p‖ := norm_add_le _ _
      _ ≤ C * |neutralCutoff N - 0| + C * |1 - (1 - neutralCutoff N)| :=
          add_le_add b1 b2
      _ = 2 * C * neutralCutoff N := by
          rw [sub_zero, abs_of_nonneg hε0, sub_sub_cancel, abs_of_nonneg hε0]
          ring
  have hboundlim : Tendsto (fun N : ℕ => 2 * C * neutralCutoff N) atTop (𝓝 (0 : ℝ)) := by
    have h := Filter.Tendsto.const_mul (2 * C) tendsto_neutralCutoff_zero
    simpa only [mul_zero] using h
  have h0 : Tendsto
      (fun N : ℕ => (∫ p in neutralCutoff N..(1 - neutralCutoff N), g p) -
        ∫ p in (0 : ℝ)..1, g p) atTop (𝓝 0) :=
    squeeze_zero_norm' hbound hboundlim
  have hadd : Tendsto (fun N : ℕ => ((∫ p in neutralCutoff N..(1 - neutralCutoff N), g p) -
      ∫ p in (0 : ℝ)..1, g p) + ∫ p in (0 : ℝ)..1, g p) atTop
      (𝓝 (0 + ∫ p in (0 : ℝ)..1, g p)) :=
    h0.add tendsto_const_nhds
  have heq : (fun N : ℕ => ∫ p in neutralCutoff N..(1 - neutralCutoff N), g p) =ᶠ[atTop]
      (fun N : ℕ => ((∫ p in neutralCutoff N..(1 - neutralCutoff N), g p) -
        ∫ p in (0 : ℝ)..1, g p) + ∫ p in (0 : ℝ)..1, g p) := by
    filter_upwards with N
    ring
  simpa only [zero_add] using hadd.congr' heq.symm

/-- Scaling the neutral expectation by `K` removes the normalizer. -/
private theorem neutralExpectation_scale_eq {N : ℕ} {v g : ℝ → ℝ} (hN : 1 < N)
    (h : ∀ p ∈ Set.Icc (neutralCutoff N) (1 - neutralCutoff N),
      v p * neutralDensity N p = g p / neutralNormalizer N) :
    neutralNormalizer N * neutralExpectation N v =
      ∫ p in neutralCutoff N..(1 - neutralCutoff N), g p := by
  have hεhalf : neutralCutoff N < 1 / 2 := neutralCutoff_lt_half hN
  have hle : neutralCutoff N ≤ 1 - neutralCutoff N := by linarith
  have hK : neutralNormalizer N ≠ 0 := ne_of_gt (neutralNormalizer_pos hN)
  have hEq : Set.EqOn (fun p => v p * neutralDensity N p)
      (fun p => g p / neutralNormalizer N)
      (Set.uIcc (neutralCutoff N) (1 - neutralCutoff N)) := by
    rw [Set.uIcc_of_le hle]
    exact h
  have hcongr : (∫ x in neutralCutoff N..(1 - neutralCutoff N), v x * neutralDensity N x) =
      (∫ x in neutralCutoff N..(1 - neutralCutoff N), g x / neutralNormalizer N) :=
    intervalIntegral.integral_congr hEq
  have hform : (fun p => g p / neutralNormalizer N) =
      (fun p => (neutralNormalizer N)⁻¹ * g p) :=
    funext fun p => div_eq_inv_mul _ _
  simp only [neutralExpectation, hcongr, hform, intervalIntegral.integral_const_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hK, one_mul]

/-- Expected additive fraction for a biallelic locus with genotypic values `a, d, -a` and
Hardy–Weinberg proportions. The uniform expectations are `a²/3 + d²/15` and `2d²/15`, giving
`η² = 1 - 2d²/(5a² + 3d²)`. The normalized neutral density is truncated at `ε = 1/(2N)`.
Its expectations have leading terms `(a² + d²/3)/K` and `d²/(3K)` and limiting fraction
`1 - d²/(3a² + 2d²)` as `N → ∞`, with `K ~ log(2N)`.
Here `η²` is the ratio of expectations, not the expectation of a pointwise ratio.

Nonzero variation (`0 < a² + d²`) is required for the ratio claims. Complete dominance
(`d = a`, hence `a ≠ 0`) gives fraction `2/3` at `p = 1/2`, uniform fraction `3/4`, neutral
limiting fraction `4/5`, and pointwise fraction tending to one as the dominant allele becomes
rare (`p → 0`). Pure overdominance (`a = 0`, hence `d ≠ 0`) gives pointwise fraction tending
to one at either endpoint. All frequency limits are taken from within `(0, 1)`.

Source: W. G. Hill, M. E. Goddard and P. M. Visscher, "Data and theory point to mainly additive
genetic variance for complex traits", PLoS Genetics 4 (2008), e1000008, Theory ("Single Locus
with Arbitrary Dominance") and Results, https://doi.org/10.1371/journal.pgen.1000008. -/
public theorem expectedAdditiveFraction_eq (a d : ℝ) (hvariation : 0 < a ^ 2 + d ^ 2) :
    uniformExpectation (fun p => addVar (biallelicFreq p) (biallelicValue a d)) =
      a ^ 2 / 3 + d ^ 2 / 15 ∧
    uniformExpectation (fun p => domVar (biallelicFreq p) (biallelicValue a d)) =
      2 * d ^ 2 / 15 ∧
    expectedAdditiveFraction uniformExpectation a d =
      1 - 2 * d ^ 2 / (5 * a ^ 2 + 3 * d ^ 2) ∧
    (∀ N : ℕ, 1 < N →
      (∀ p ∈ Set.Icc (neutralCutoff N) (1 - neutralCutoff N), 0 ≤ neutralDensity N p) ∧
      IntervalIntegrable (neutralDensity N) volume (neutralCutoff N) (1 - neutralCutoff N) ∧
      neutralExpectation N (fun _ => 1) = 1) ∧
    Tendsto (fun N : ℕ => neutralNormalizer N / Real.log (2 * (N : ℝ)))
      atTop (𝓝 (1 : ℝ)) ∧
    Tendsto (fun N : ℕ => neutralNormalizer N *
      neutralExpectation N (fun p => addVar (biallelicFreq p) (biallelicValue a d)))
      atTop (𝓝 (a ^ 2 + d ^ 2 / 3)) ∧
    Tendsto (fun N : ℕ => neutralNormalizer N *
      neutralExpectation N (fun p => domVar (biallelicFreq p) (biallelicValue a d)))
      atTop (𝓝 (d ^ 2 / 3)) ∧
    Tendsto (fun N : ℕ => expectedAdditiveFraction (neutralExpectation N) a d)
      atTop (𝓝 (1 - d ^ 2 / (3 * a ^ 2 + 2 * d ^ 2))) ∧
    (d = a →
      additiveFraction a d (1 / 2) = 2 / 3 ∧
      expectedAdditiveFraction uniformExpectation a d = 3 / 4 ∧
      Tendsto (fun N : ℕ => expectedAdditiveFraction (neutralExpectation N) a d)
        atTop (𝓝 (4 / 5 : ℝ)) ∧
      Tendsto (additiveFraction a d) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 1)) ∧
    (a = 0 →
      Tendsto (additiveFraction a d) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 1) ∧
      Tendsto (additiveFraction a d) (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 1)) := by
  have h1 : uniformExpectation (fun p => addVar (biallelicFreq p) (biallelicValue a d)) =
      a ^ 2 / 3 + d ^ 2 / 15 := by
    have hF : ∀ p : ℝ, 2 * p * (1 - p) * (a + d * (1 - p - p)) ^ 2 =
        0 + ((2 * a ^ 2 + 4 * a * d + 2 * d ^ 2) * p +
          ((-2 * a ^ 2 - 12 * a * d - 10 * d ^ 2) * p ^ 2 +
            ((8 * a * d + 16 * d ^ 2) * p ^ 3 + (-8 * d ^ 2) * p ^ 4))) := by
      intro p
      ring
    simp only [uniformExpectation, addVar_biallelic, hF, integral_poly01]
    ring
  have h2 : uniformExpectation (fun p => domVar (biallelicFreq p) (biallelicValue a d)) =
      2 * d ^ 2 / 15 := by
    have hG : ∀ p : ℝ, (2 * p * (1 - p) * d) ^ 2 =
        0 + (0 * p + ((4 * d ^ 2) * p ^ 2 +
          ((-8 * d ^ 2) * p ^ 3 + (4 * d ^ 2) * p ^ 4))) := by
      intro p
      ring
    simp only [uniformExpectation, domVar_biallelic, hG, integral_poly01]
    ring
  have h3 : expectedAdditiveFraction uniformExpectation a d =
      1 - 2 * d ^ 2 / (5 * a ^ 2 + 3 * d ^ 2) := by
    have hEGV := uniformExpectation_genVar_add a d
    have hpos : (0 : ℝ) < 5 * a ^ 2 + 3 * d ^ 2 := by
      have h2sq := sq_nonneg a
      linarith
    have hD1 : (a ^ 2 / 3 + d ^ 2 / 15) + 2 * d ^ 2 / 15 ≠ 0 :=
      ne_of_gt (by linarith)
    have hrhs : (1 : ℝ) - 2 * d ^ 2 / (5 * a ^ 2 + 3 * d ^ 2) =
        (5 * a ^ 2 + 3 * d ^ 2 - 2 * d ^ 2) / (5 * a ^ 2 + 3 * d ^ 2) := by
      rw [sub_div, div_self (ne_of_gt hpos)]
    simp only [expectedAdditiveFraction, hEGV, h1, h2, hrhs]
    rw [div_eq_div_iff hD1 (ne_of_gt hpos)]
    ring
  have h4 : ∀ N : ℕ, 1 < N →
      (∀ p ∈ Set.Icc (neutralCutoff N) (1 - neutralCutoff N), 0 ≤ neutralDensity N p) ∧
      IntervalIntegrable (neutralDensity N) volume (neutralCutoff N)
        (1 - neutralCutoff N) ∧
      neutralExpectation N (fun _ => 1) = 1 := by
    intro N hN
    have hεpos : 0 < neutralCutoff N := neutralCutoff_pos (by omega : N ≠ 0)
    have hεhalf : neutralCutoff N < 1 / 2 := neutralCutoff_lt_half hN
    have hKpos : 0 < neutralNormalizer N := neutralNormalizer_pos hN
    have hK : neutralNormalizer N ≠ 0 := ne_of_gt hKpos
    have hle : neutralCutoff N ≤ 1 - neutralCutoff N := by linarith
    have hε1 : neutralCutoff N < 1 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      have hp0 : (0 : ℝ) < p := lt_of_lt_of_le hεpos hp.1
      have hp1 : (0 : ℝ) < 1 - p := by linarith [hp.2, hεpos]
      have hpos : (0 : ℝ) < 2 * neutralNormalizer N * p * (1 - p) :=
        mul_pos (mul_pos (mul_pos two_pos hKpos) hp0) hp1
      simp only [neutralDensity]
      exact le_of_lt (one_div_pos.mpr hpos)
    · exact (neutralDensity_continuousOn hN).intervalIntegrable
    · have hinv : (∫ p in neutralCutoff N..(1 - neutralCutoff N), p⁻¹) =
          neutralNormalizer N :=
        integral_inv_of_pos hεpos (by linarith : (0 : ℝ) < 1 - neutralCutoff N)
      have hcomp : (∫ p in neutralCutoff N..(1 - neutralCutoff N), ((1 : ℝ) - p)⁻¹) =
          ∫ p in neutralCutoff N..(1 - neutralCutoff N), p⁻¹ := by
        have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹) (1 : ℝ)
          (a := neutralCutoff N) (b := 1 - neutralCutoff N)
        simpa only [sub_sub_cancel] using h
      have h1 : IntervalIntegrable
          (fun p : ℝ => (2 * neutralNormalizer N)⁻¹ * p⁻¹) volume
          (neutralCutoff N) (1 - neutralCutoff N) := by
        have hCO : ContinuousOn (fun p : ℝ => (2 * neutralNormalizer N)⁻¹ * p⁻¹)
            (Set.uIcc (neutralCutoff N) (1 - neutralCutoff N)) := by
          rw [Set.uIcc_of_le hle]
          have hnz : ∀ p ∈ Set.Icc (neutralCutoff N) (1 - neutralCutoff N),
              p ≠ 0 := by
            intro p hp
            exact ne_of_gt (lt_of_lt_of_le hεpos hp.1)
          have hinvCO : ContinuousOn (fun p : ℝ => p⁻¹)
              (Set.Icc (neutralCutoff N) (1 - neutralCutoff N)) :=
            continuousOn_id.inv₀ hnz
          exact hinvCO.const_mul _
        exact hCO.intervalIntegrable
      have h2 : IntervalIntegrable
          (fun p : ℝ => (2 * neutralNormalizer N)⁻¹ * (1 - p)⁻¹) volume
          (neutralCutoff N) (1 - neutralCutoff N) := by
        have hCO : ContinuousOn
            (fun p : ℝ => (2 * neutralNormalizer N)⁻¹ * (1 - p)⁻¹)
            (Set.uIcc (neutralCutoff N) (1 - neutralCutoff N)) := by
          rw [Set.uIcc_of_le hle]
          have hsub : ContinuousOn (fun p : ℝ => (1 : ℝ) - p)
              (Set.Icc (neutralCutoff N) (1 - neutralCutoff N)) :=
            continuousOn_const.sub continuousOn_id
          have hnz : ∀ p ∈ Set.Icc (neutralCutoff N) (1 - neutralCutoff N),
              (1 : ℝ) - p ≠ 0 := by
            intro p hp
            exact ne_of_gt (by linarith [hp.2, hεpos] : (0 : ℝ) < 1 - p)
          have hinvCO : ContinuousOn (fun p : ℝ => (1 - p)⁻¹)
              (Set.Icc (neutralCutoff N) (1 - neutralCutoff N)) :=
            hsub.inv₀ hnz
          exact hinvCO.const_mul _
        exact hCO.intervalIntegrable
      have hadd := intervalIntegral.integral_add h1 h2
      have hEq : Set.EqOn (neutralDensity N)
          (fun p => (2 * neutralNormalizer N)⁻¹ * p⁻¹ +
            (2 * neutralNormalizer N)⁻¹ * (1 - p)⁻¹)
          (Set.uIcc (neutralCutoff N) (1 - neutralCutoff N)) := by
        rw [Set.uIcc_of_le hle]
        intro p hp
        have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le hεpos hp.1)
        have hp1 : (1 : ℝ) - p ≠ 0 :=
          ne_of_gt (by linarith [hp.2, hεpos] : (0 : ℝ) < 1 - p)
        simp only [neutralDensity]
        field_simp
        ring
      have hcongr : (∫ x in neutralCutoff N..(1 - neutralCutoff N), neutralDensity N x) =
          (∫ x in neutralCutoff N..(1 - neutralCutoff N),
            (2 * neutralNormalizer N)⁻¹ * x⁻¹ +
              (2 * neutralNormalizer N)⁻¹ * (1 - x)⁻¹) :=
        intervalIntegral.integral_congr hEq
      have h2K : 2 * neutralNormalizer N ≠ 0 := mul_ne_zero two_ne_zero hK
      simp only [neutralExpectation, one_mul, hcongr, hadd,
        intervalIntegral.integral_const_mul, hinv,
        hcomp]
      rw [← mul_add, ← two_mul, inv_mul_cancel₀ h2K]
  have h5 : Tendsto (fun N : ℕ => neutralNormalizer N / Real.log (2 * (N : ℝ))) atTop
      (𝓝 (1 : ℝ)) := by
    have h2N : Tendsto (fun N : ℕ => 2 * (N : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
        tendsto_natCast_atTop_atTop
    have hL : Tendsto (fun N : ℕ => Real.log (2 * (N : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp h2N
    have hw : Tendsto (fun N : ℕ => (Real.log (2 * (N : ℝ)))⁻¹) atTop (𝓝 (0 : ℝ)) :=
      hL.inv_tendsto_atTop
    have harg0 : Tendsto (fun N : ℕ => (2 * (N : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp h2N
    have hu_arg : Tendsto (fun N : ℕ => 1 - (2 * (N : ℝ))⁻¹) atTop (𝓝 (1 : ℝ)) := by
      have h : Tendsto (fun N : ℕ => 1 - (2 * (N : ℝ))⁻¹) atTop (𝓝 ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub harg0
      simpa only [sub_zero] using h
    have hu : Tendsto (fun N : ℕ => Real.log (1 - (2 * (N : ℝ))⁻¹)) atTop
        (𝓝 (0 : ℝ)) := by
      have hlog := (Real.continuousAt_log one_ne_zero).tendsto
      have h := hlog.comp hu_arg
      have h' : Tendsto (fun N : ℕ => Real.log (1 - (2 * (N : ℝ))⁻¹)) atTop
          (𝓝 (Real.log 1)) := h
      simpa only [Real.log_one] using h'
    have hprod : Tendsto
        (fun N : ℕ => Real.log (1 - (2 * (N : ℝ))⁻¹) * (Real.log (2 * (N : ℝ)))⁻¹)
        atTop (𝓝 (0 : ℝ)) := by
      have h := hu.mul hw
      simpa only [mul_zero] using h
    have hsum : Tendsto
        (fun N : ℕ => 1 + Real.log (1 - (2 * (N : ℝ))⁻¹) * (Real.log (2 * (N : ℝ)))⁻¹)
        atTop (𝓝 (1 : ℝ)) := by
      have h : Tendsto
          (fun N : ℕ => 1 + Real.log (1 - (2 * (N : ℝ))⁻¹) *
            (Real.log (2 * (N : ℝ)))⁻¹) atTop (𝓝 ((1 : ℝ) + 0)) :=
        tendsto_const_nhds.add hprod
      simpa only [add_zero] using h
    have heq : (fun N : ℕ => neutralNormalizer N / Real.log (2 * (N : ℝ))) =ᶠ[atTop]
        (fun N : ℕ => 1 + Real.log (1 - (2 * (N : ℝ))⁻¹) *
          (Real.log (2 * (N : ℝ)))⁻¹) := by
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hN1 : 1 < N := by omega
      have hN0 : N ≠ 0 := by omega
      have hK : neutralNormalizer N = Real.log (2 * (N : ℝ) - 1) := by
        simp only [neutralNormalizer]
        rw [neutralCutoff_ratio hN0]
      have hNc : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
      have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by
        have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        exact mul_pos two_pos hNp
      have h2N : (2 : ℝ) * (N : ℝ) ≠ 0 := ne_of_gt h2Npos
      have hNge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hLpos : (0 : ℝ) < Real.log (2 * (N : ℝ)) :=
        Real.log_pos (by linarith)
      have hL : Real.log (2 * (N : ℝ)) ≠ 0 := ne_of_gt hLpos
      have hfactor : (2 : ℝ) * (N : ℝ) - 1 = 2 * (N : ℝ) * (1 - (2 * (N : ℝ))⁻¹) := by
        rw [mul_sub, mul_one, mul_inv_cancel₀ h2N]
      have harg : (1 : ℝ) - (2 * (N : ℝ))⁻¹ = (2 * (N : ℝ) - 1) / (2 * (N : ℝ)) := by
        rw [eq_div_iff h2N, sub_mul, one_mul, inv_mul_cancel₀ h2N]
      have hargpos : (0 : ℝ) < 1 - (2 * (N : ℝ))⁻¹ := by
        rw [harg]
        exact div_pos (by linarith) h2Npos
      have harg' : (1 : ℝ) - (2 * (N : ℝ))⁻¹ ≠ 0 := ne_of_gt hargpos
      have hlog : Real.log (2 * (N : ℝ) - 1) =
          Real.log (2 * (N : ℝ)) + Real.log (1 - (2 * (N : ℝ))⁻¹) := by
        conv_lhs => rw [hfactor]
        exact Real.log_mul h2N harg'
      rw [hK, hlog]
      rw [add_div, div_self hL, div_eq_mul_inv]
    exact hsum.congr' heq.symm
  have h6 : Tendsto (fun N : ℕ => neutralNormalizer N *
      neutralExpectation N (fun p => addVar (biallelicFreq p) (biallelicValue a d)))
      atTop (𝓝 (a ^ 2 + d ^ 2 / 3)) := by
    have hval : (∫ p in (0 : ℝ)..1, (a + d * (1 - 2 * p)) ^ 2) = a ^ 2 + d ^ 2 / 3 := by
      have hF : ∀ p : ℝ, (a + d * (1 - 2 * p)) ^ 2 =
          (a ^ 2 + 2 * a * d + d ^ 2) + ((-4 * a * d - 4 * d ^ 2) * p +
            ((4 * d ^ 2) * p ^ 2 + (0 * p ^ 3 + 0 * p ^ 4))) := by
        intro p
        ring
      simp only [hF, integral_poly01]
      ring
    have hbound : ∀ p ∈ Set.Icc (0 : ℝ) 1,
        ‖(a + d * (1 - 2 * p)) ^ 2‖ ≤ (|a| + |d|) ^ 2 := by
      intro p hp
      have h1 : |1 - 2 * p| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hp.1, hp.2]
      have h2 : |a + d * (1 - 2 * p)| ≤ |a| + |d| := by
        have hmul : |d| * |1 - 2 * p| ≤ |d| * 1 :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg d)
        calc |a + d * (1 - 2 * p)| ≤ |a| + |d * (1 - 2 * p)| := abs_add_le _ _
          _ = |a| + |d| * |1 - 2 * p| := by rw [abs_mul]
          _ ≤ |a| + |d| * 1 := by linarith
          _ = |a| + |d| := by rw [mul_one]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (a + d * (1 - 2 * p))), sq_le_sq,
        abs_of_nonneg (add_nonneg (abs_nonneg a) (abs_nonneg d))]
      exact h2
    have hcont : Continuous fun p => (a + d * (1 - 2 * p)) ^ 2 := by continuity
    have hlim := tendsto_neutral_integral hcont hbound
    have heq : (fun N : ℕ => neutralNormalizer N *
        neutralExpectation N (fun p => addVar (biallelicFreq p) (biallelicValue a d))) =ᶠ[atTop]
        (fun N : ℕ => ∫ p in neutralCutoff N..(1 - neutralCutoff N),
          (a + d * (1 - 2 * p)) ^ 2) := by
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hN1 : 1 < N := by omega
      have hεpos : 0 < neutralCutoff N := neutralCutoff_pos (by omega : N ≠ 0)
      have hεhalf : neutralCutoff N < 1 / 2 := neutralCutoff_lt_half hN1
      have hK : neutralNormalizer N ≠ 0 := ne_of_gt (neutralNormalizer_pos hN1)
      have h : ∀ p ∈ Set.Icc (neutralCutoff N) (1 - neutralCutoff N),
          addVar (biallelicFreq p) (biallelicValue a d) * neutralDensity N p =
            (a + d * (1 - 2 * p)) ^ 2 / neutralNormalizer N := by
        intro p hp
        have hp0 : (0 : ℝ) < p := lt_of_lt_of_le hεpos hp.1
        have hp1 : (0 : ℝ) < 1 - p := by linarith [hp.2, hεpos]
        have hB : 2 * neutralNormalizer N * p * (1 - p) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hK)
            (ne_of_gt hp0)) (ne_of_gt hp1)
        simp only [addVar_biallelic, neutralDensity]
        rw [mul_one_div, div_eq_div_iff hB hK]
        ring
      exact neutralExpectation_scale_eq hN1 h
    have hlim2 : Tendsto
        (fun N : ℕ => ∫ p in neutralCutoff N..(1 - neutralCutoff N),
          (a + d * (1 - 2 * p)) ^ 2) atTop (𝓝 (a ^ 2 + d ^ 2 / 3)) := by
      simpa only [hval] using hlim
    exact hlim2.congr' heq.symm
  have h7 : Tendsto (fun N : ℕ => neutralNormalizer N *
      neutralExpectation N (fun p => domVar (biallelicFreq p) (biallelicValue a d)))
      atTop (𝓝 (d ^ 2 / 3)) := by
    have hval : (∫ p in (0 : ℝ)..1, 2 * d ^ 2 * p * (1 - p)) = d ^ 2 / 3 := by
      have hF : ∀ p : ℝ, 2 * d ^ 2 * p * (1 - p) =
          0 + ((2 * d ^ 2) * p + ((-2 * d ^ 2) * p ^ 2 + (0 * p ^ 3 + 0 * p ^ 4))) := by
        intro p
        ring
      simp only [hF, integral_poly01]
      ring
    have hbound : ∀ p ∈ Set.Icc (0 : ℝ) 1,
        ‖2 * d ^ 2 * p * (1 - p)‖ ≤ 2 * d ^ 2 := by
      intro p hp
      have hnn : (0 : ℝ) ≤ 2 * d ^ 2 * p * (1 - p) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg d))
          hp.1) (by linarith [hp.2] : (0 : ℝ) ≤ 1 - p)
      have hle : p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (p - 1 / 2)]
      have h2nn : (0 : ℝ) ≤ 2 * d ^ 2 :=
        mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg d)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc (2 * d ^ 2 * p * (1 - p)) = 2 * d ^ 2 * (p * (1 - p)) := by ring
        _ ≤ 2 * d ^ 2 * 1 := mul_le_mul_of_nonneg_left hle h2nn
        _ = 2 * d ^ 2 := mul_one _
    have hcont : Continuous fun p => 2 * d ^ 2 * p * (1 - p) := by continuity
    have hlim := tendsto_neutral_integral hcont hbound
    have heq : (fun N : ℕ => neutralNormalizer N *
        neutralExpectation N (fun p => domVar (biallelicFreq p) (biallelicValue a d))) =ᶠ[atTop]
        (fun N : ℕ => ∫ p in neutralCutoff N..(1 - neutralCutoff N),
          2 * d ^ 2 * p * (1 - p)) := by
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hN1 : 1 < N := by omega
      have hεpos : 0 < neutralCutoff N := neutralCutoff_pos (by omega : N ≠ 0)
      have hεhalf : neutralCutoff N < 1 / 2 := neutralCutoff_lt_half hN1
      have hK : neutralNormalizer N ≠ 0 := ne_of_gt (neutralNormalizer_pos hN1)
      have h : ∀ p ∈ Set.Icc (neutralCutoff N) (1 - neutralCutoff N),
          domVar (biallelicFreq p) (biallelicValue a d) * neutralDensity N p =
            2 * d ^ 2 * p * (1 - p) / neutralNormalizer N := by
        intro p hp
        have hp0 : (0 : ℝ) < p := lt_of_lt_of_le hεpos hp.1
        have hp1 : (0 : ℝ) < 1 - p := by linarith [hp.2, hεpos]
        have hB : 2 * neutralNormalizer N * p * (1 - p) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hK)
            (ne_of_gt hp0)) (ne_of_gt hp1)
        simp only [domVar_biallelic, neutralDensity]
        rw [mul_one_div, div_eq_div_iff hB hK]
        ring
      exact neutralExpectation_scale_eq hN1 h
    have hlim2 : Tendsto
        (fun N : ℕ => ∫ p in neutralCutoff N..(1 - neutralCutoff N),
          2 * d ^ 2 * p * (1 - p)) atTop (𝓝 (d ^ 2 / 3)) := by
      simpa only [hval] using hlim
    exact hlim2.congr' heq.symm
  have h8 : Tendsto (fun N : ℕ => expectedAdditiveFraction (neutralExpectation N) a d)
      atTop (𝓝 (1 - d ^ 2 / (3 * a ^ 2 + 2 * d ^ 2))) := by
    have hpos : (0 : ℝ) < 3 * a ^ 2 + 2 * d ^ 2 := by
      have h2sq := sq_nonneg a
      linarith
    have hAD : (a ^ 2 + d ^ 2 / 3) + d ^ 2 / 3 ≠ 0 :=
      ne_of_gt (by linarith)
    have hGV : Tendsto (fun N : ℕ => neutralNormalizer N *
        neutralExpectation N (fun p => genVar (biallelicFreq p) (biallelicValue a d)))
        atTop (𝓝 ((a ^ 2 + d ^ 2 / 3) + d ^ 2 / 3)) := by
      have hadd := h6.add h7
      have heq : (fun N : ℕ => neutralNormalizer N *
          neutralExpectation N (fun p => genVar (biallelicFreq p) (biallelicValue a d))) =ᶠ[atTop]
          (fun N : ℕ => neutralNormalizer N *
            neutralExpectation N (fun p => addVar (biallelicFreq p) (biallelicValue a d)) +
            neutralNormalizer N *
              neutralExpectation N
                (fun p => domVar (biallelicFreq p) (biallelicValue a d))) := by
        filter_upwards [eventually_ge_atTop 2] with N hN
        have hN1 : 1 < N := by omega
        have hEGV := neutralExpectation_genVar_add hN1 a d
        simp only [hEGV]
        ring
      exact hadd.congr' heq.symm
    have hdiv := h6.div hGV hAD
    have hval : (a ^ 2 + d ^ 2 / 3) / ((a ^ 2 + d ^ 2 / 3) + d ^ 2 / 3) =
        1 - d ^ 2 / (3 * a ^ 2 + 2 * d ^ 2) := by
      have hrhs : (1 : ℝ) - d ^ 2 / (3 * a ^ 2 + 2 * d ^ 2) =
          (3 * a ^ 2 + 2 * d ^ 2 - d ^ 2) / (3 * a ^ 2 + 2 * d ^ 2) := by
        rw [sub_div, div_self (ne_of_gt hpos)]
      rw [hrhs, div_eq_div_iff hAD (ne_of_gt hpos)]
      ring
    have heq : (fun N : ℕ => expectedAdditiveFraction (neutralExpectation N) a d) =ᶠ[atTop]
        ((fun N : ℕ => neutralNormalizer N *
          neutralExpectation N (fun p => addVar (biallelicFreq p) (biallelicValue a d))) /
        (fun N : ℕ => neutralNormalizer N *
          neutralExpectation N (fun p => genVar (biallelicFreq p) (biallelicValue a d)))) := by
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hN1 : 1 < N := by omega
      have hK : neutralNormalizer N ≠ 0 := ne_of_gt (neutralNormalizer_pos hN1)
      simp only [expectedAdditiveFraction, Pi.div_apply]
      exact (mul_div_mul_left _ _ hK).symm
    have htarget : Tendsto (fun N : ℕ => expectedAdditiveFraction (neutralExpectation N) a d)
        atTop (𝓝 ((a ^ 2 + d ^ 2 / 3) / ((a ^ 2 + d ^ 2 / 3) + d ^ 2 / 3))) :=
      hdiv.congr' heq.symm
    simpa only [hval] using htarget
  have h9 : (d = a →
      additiveFraction a d (1 / 2) = 2 / 3 ∧
      expectedAdditiveFraction uniformExpectation a d = 3 / 4 ∧
      Tendsto (fun N : ℕ => expectedAdditiveFraction (neutralExpectation N) a d)
        atTop (𝓝 (4 / 5 : ℝ)) ∧
      Tendsto (additiveFraction a d) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 1)) := by
    intro hd
    have hd' : a = d := hd.symm
    subst hd'
    have ha : a ≠ 0 := by
      intro h
      rw [h] at hvariation
      norm_num at hvariation
    have h2 : (0 : ℝ) < a ^ 2 := sq_pos_of_ne_zero ha
    have hAVhalf : addVar (biallelicFreq (1 / 2)) (biallelicValue a a) = a ^ 2 / 2 := by
      rw [addVar_biallelic]
      ring
    have hDVhalf : domVar (biallelicFreq (1 / 2)) (biallelicValue a a) = a ^ 2 / 4 := by
      rw [domVar_biallelic]
      ring
    have hGVhalf : genVar (biallelicFreq (1 / 2)) (biallelicValue a a) = 3 * a ^ 2 / 4 := by
      rw [genVar_biallelic, hAVhalf, hDVhalf]
      ring
    have hfrac12 : additiveFraction a a (1 / 2) = 2 / 3 := by
      have hne : (3 : ℝ) * a ^ 2 / 4 ≠ 0 := ne_of_gt (by linarith)
      simp only [additiveFraction, hAVhalf, hGVhalf]
      rw [div_eq_div_iff hne (by norm_num : (3 : ℝ) ≠ 0)]
      ring
    have huni34 : expectedAdditiveFraction uniformExpectation a a = 3 / 4 := by
      have hD : 5 * a ^ 2 + 3 * a ^ 2 ≠ 0 := ne_of_gt (by linarith)
      have hrhs : (1 : ℝ) - 2 * a ^ 2 / (5 * a ^ 2 + 3 * a ^ 2) =
          (5 * a ^ 2 + 3 * a ^ 2 - 2 * a ^ 2) / (5 * a ^ 2 + 3 * a ^ 2) := by
        rw [sub_div, div_self hD]
      rw [h3, hrhs, div_eq_div_iff hD (by norm_num : (4 : ℝ) ≠ 0)]
      ring
    have hneu45 : Tendsto (fun N : ℕ => expectedAdditiveFraction (neutralExpectation N) a a)
        atTop (𝓝 (4 / 5 : ℝ)) := by
      have hD : 3 * a ^ 2 + 2 * a ^ 2 ≠ 0 := ne_of_gt (by linarith)
      have hval : (1 : ℝ) - a ^ 2 / (3 * a ^ 2 + 2 * a ^ 2) = 4 / 5 := by
        have hrhs : (1 : ℝ) - a ^ 2 / (3 * a ^ 2 + 2 * a ^ 2) =
            (3 * a ^ 2 + 2 * a ^ 2 - a ^ 2) / (3 * a ^ 2 + 2 * a ^ 2) := by
          rw [sub_div, div_self hD]
        rw [hrhs, div_eq_div_iff hD (by norm_num : (5 : ℝ) ≠ 0)]
        ring
      simpa only [hval] using h8
    have hlim0 : Tendsto (additiveFraction a a) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 1) := by
      have hpeq : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
          additiveFraction a a p = 2 * (1 - p) / (2 - p) := by
        intro p hp
        have hp0 : (0 : ℝ) < p := hp.1
        have h1p : (0 : ℝ) < 1 - p := by linarith [hp.2]
        have h2p : (2 : ℝ) - p ≠ 0 := ne_of_gt (by linarith)
        have hDVpos : (0 : ℝ) < (2 * p * (1 - p) * a) ^ 2 :=
          sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
            (ne_of_gt hp0)) (ne_of_gt h1p)) ha)
        have hAVnn : (0 : ℝ) ≤ 2 * p * (1 - p) * (a + a * (1 - p - p)) ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
            (le_of_lt hp0)) (le_of_lt h1p)) (sq_nonneg _)
        have hG : 2 * p * (1 - p) * (a + a * (1 - p - p)) ^ 2 +
            (2 * p * (1 - p) * a) ^ 2 ≠ 0 :=
          ne_of_gt (by linarith)
        simp only [additiveFraction, genVar_biallelic, addVar_biallelic,
          domVar_biallelic]
        rw [div_eq_div_iff hG h2p]
        ring
      have heq : additiveFraction a a =ᶠ[𝓝[Set.Ioo (0 : ℝ) 1] 0]
          (fun p : ℝ => 2 * (1 - p) / (2 - p)) := by
        filter_upwards [self_mem_nhdsWithin] with p hp
        exact hpeq p hp
      have hnum : Tendsto (fun p : ℝ => 2 * (1 - p)) (𝓝 (0 : ℝ)) (𝓝 (2 * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_id)
      have hden : Tendsto (fun p : ℝ => 2 - p) (𝓝 (0 : ℝ)) (𝓝 ((2 : ℝ) - 0)) :=
        tendsto_const_nhds.sub tendsto_id
      have hdiv := hnum.div hden (by norm_num : ((2 : ℝ) - 0) ≠ 0)
      have hval : (2 : ℝ) * (1 - 0) / (2 - 0) = 1 := by norm_num
      have hlim : Tendsto (fun p : ℝ => 2 * (1 - p) / (2 - p))
          (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 (1 : ℝ)) := by
        have h' : Tendsto (fun p : ℝ => 2 * (1 - p) / (2 - p)) (𝓝 (0 : ℝ))
            (𝓝 (2 * (1 - 0) / (2 - 0))) := hdiv
        simpa only [hval] using
          tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioo (0 : ℝ) 1) h'
      exact hlim.congr' heq.symm
    exact ⟨hfrac12, huni34, hneu45, hlim0⟩
  have h10 : (a = 0 →
      Tendsto (additiveFraction a d) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 1) ∧
      Tendsto (additiveFraction a d) (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 1)) := by
    intro ha0
    subst ha0
    have hd : d ≠ 0 := by
      intro h
      rw [h] at hvariation
      norm_num at hvariation
    have hpeq : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
        additiveFraction 0 d p = (1 - 2 * p) ^ 2 / (1 - 2 * p + 2 * p ^ 2) := by
      intro p hp
      have hp0 : (0 : ℝ) < p := hp.1
      have h1p : (0 : ℝ) < 1 - p := by linarith [hp.2]
      have hden : (0 : ℝ) < 1 - 2 * p + 2 * p ^ 2 := by
        nlinarith [sq_nonneg (p - 1 / 2)]
      have hDVpos : (0 : ℝ) < (2 * p * (1 - p) * d) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
          (ne_of_gt hp0)) (ne_of_gt h1p)) hd)
      have hAVnn : (0 : ℝ) ≤ 2 * p * (1 - p) * (0 + d * (1 - p - p)) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
          (le_of_lt hp0)) (le_of_lt h1p)) (sq_nonneg _)
      have hG : 2 * p * (1 - p) * (0 + d * (1 - p - p)) ^ 2 +
          (2 * p * (1 - p) * d) ^ 2 ≠ 0 :=
        ne_of_gt (by linarith)
      simp only [additiveFraction, genVar_biallelic, addVar_biallelic,
        domVar_biallelic]
      rw [div_eq_div_iff hG (ne_of_gt hden)]
      ring
    have heq0 : additiveFraction 0 d =ᶠ[𝓝[Set.Ioo (0 : ℝ) 1] 0]
        (fun p : ℝ => (1 - 2 * p) ^ 2 / (1 - 2 * p + 2 * p ^ 2)) := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      exact hpeq p hp
    have heq1 : additiveFraction 0 d =ᶠ[𝓝[Set.Ioo (0 : ℝ) 1] 1]
        (fun p : ℝ => (1 - 2 * p) ^ 2 / (1 - 2 * p + 2 * p ^ 2)) := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      exact hpeq p hp
    have hnum0 : Tendsto (fun p : ℝ => (1 - 2 * p) ^ 2) (𝓝 (0 : ℝ))
        (𝓝 ((1 - 2 * 0) ^ 2)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)).pow 2
    have hden0 : Tendsto (fun p : ℝ => 1 - 2 * p + 2 * p ^ 2) (𝓝 (0 : ℝ))
        (𝓝 (1 - 2 * 0 + 2 * 0 ^ 2)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)).add
        (tendsto_const_nhds.mul (tendsto_id.pow 2))
    have hdiv0 := hnum0.div hden0 (by norm_num : ((1 : ℝ) - 2 * 0 + 2 * 0 ^ 2) ≠ 0)
    have hval0 : ((1 - 2 * 0) ^ 2) / (1 - 2 * 0 + 2 * 0 ^ 2) = (1 : ℝ) := by norm_num
    have hlim0 : Tendsto (fun p : ℝ => (1 - 2 * p) ^ 2 / (1 - 2 * p + 2 * p ^ 2))
        (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 (1 : ℝ)) := by
      have h' : Tendsto (fun p : ℝ => (1 - 2 * p) ^ 2 / (1 - 2 * p + 2 * p ^ 2))
          (𝓝 (0 : ℝ)) (𝓝 (((1 - 2 * 0) ^ 2) / (1 - 2 * 0 + 2 * 0 ^ 2))) := hdiv0
      simpa only [hval0] using
        tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioo (0 : ℝ) 1) h'
    have hnum1 : Tendsto (fun p : ℝ => (1 - 2 * p) ^ 2) (𝓝 (1 : ℝ))
        (𝓝 ((1 - 2 * 1) ^ 2)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)).pow 2
    have hden1 : Tendsto (fun p : ℝ => 1 - 2 * p + 2 * p ^ 2) (𝓝 (1 : ℝ))
        (𝓝 (1 - 2 * 1 + 2 * 1 ^ 2)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)).add
        (tendsto_const_nhds.mul (tendsto_id.pow 2))
    have hdiv1 := hnum1.div hden1 (by norm_num : ((1 : ℝ) - 2 * 1 + 2 * 1 ^ 2) ≠ 0)
    have hval1 : ((1 - 2 * 1) ^ 2) / (1 - 2 * 1 + 2 * 1 ^ 2) = (1 : ℝ) := by norm_num
    have hlim1 : Tendsto (fun p : ℝ => (1 - 2 * p) ^ 2 / (1 - 2 * p + 2 * p ^ 2))
        (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 (1 : ℝ)) := by
      have h' : Tendsto (fun p : ℝ => (1 - 2 * p) ^ 2 / (1 - 2 * p + 2 * p ^ 2))
          (𝓝 (1 : ℝ)) (𝓝 (((1 - 2 * 1) ^ 2) / (1 - 2 * 1 + 2 * 1 ^ 2))) := hdiv1
      simpa only [hval1] using
        tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioo (0 : ℝ) 1) h'
    exact ⟨hlim0.congr' heq0.symm, hlim1.congr' heq1.symm⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

end WantedExt.Biology.ExpectedAdditiveFractionWanted
