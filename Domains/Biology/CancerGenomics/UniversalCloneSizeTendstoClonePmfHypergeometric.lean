/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.UniversalCloneSize
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Hypergeometric limit law for exponential-type growth

The limiting clone size probabilities for a general growth function with positive growth exponent
and death rate `0 ≤ β < 1` have hypergeometric expressions, including the extinction probability.

## References

* M. D. Nicholson, T. Antal, *Universal asymptotic clone size distribution for general population
  growth*, Bull. Math. Biol. 78 (2016) 2243–2276, <https://doi.org/10.1007/s11538-016-0221-x>;
  numbering from arXiv:1604.04936v2: Corollary 1.
-/

@[expose] public section

open Real Filter Topology
open Domains.Biology.CancerGenomics.UniversalCloneSize
open Set MeasureTheory MathlibExt.Probability.LinearBirthDeath

namespace Domains.Biology.CancerGenomics.UniversalCloneSizeTendstoClonePmfHypergeometric

private lemma beta_nat (a : ℝ) (ha : 0 < a) (j : ℕ) :
    (∫ x in Ioo (0 : ℝ) 1, x ^ j * (1 - x) ^ a) =
      (j.factorial : ℝ) / (ascPochhammer ℝ (j + 1)).eval (a + 1) := by
  have hcast : (((ascPochhammer ℝ (j + 1)).eval (a + 1) : ℝ) : ℂ) =
      (ascPochhammer ℂ (j + 1)).eval ((a + 1 : ℝ) : ℂ) := by
    rw [ascPochhammer_eval₂ Complex.ofRealHom]
    change Complex.ofRealHom _ = Polynomial.eval₂ Complex.ofRealHom (Complex.ofRealHom (a + 1)) _
    rw [Polynomial.eval₂_at_apply]
  have hgam := Complex.Gamma_add_nat_div_Gamma_eq ((a + 1 : ℝ) : ℂ) (n := j + 1)
    (fun k h => by
      have hr := congrArg Complex.re h
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hr
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith)
  have hvalue := Complex.betaIntegral_eq_Gamma_mul_div
    (u := ((a + 1 : ℝ) : ℂ)) (v := ((j + 1 : ℕ) : ℂ))
    (by simpa using (show 0 < a + 1 by linarith)) (by norm_cast; exact Nat.succ_pos j)
  have hi : (∫ x in Ioo (0 : ℝ) 1, (↑(x ^ j * (1 - x) ^ a) : ℂ)) =
      Complex.betaIntegral ((j + 1 : ℕ) : ℂ) ((a + 1 : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Complex.ofReal_add,
      Complex.ofReal_one, Complex.cpow_natCast, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [Complex.ofReal_cpow (sub_nonneg.2 hx.2.le)]
    norm_cast
  rw [Complex.betaIntegral_symm] at hi
  rw [hvalue] at hi
  have hG : Complex.Gamma ((a + 1 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.Gamma_ofReal]
    exact_mod_cast (Real.Gamma_pos_of_pos (by linarith : 0 < a + 1)).ne'
  have hp : (ascPochhammer ℝ (j + 1)).eval (a + 1) ≠ 0 :=
    (ascPochhammer_pos _ _ (by linarith : 0 < a + 1)).ne'
  rw [← hcast, div_eq_iff hG] at hgam
  rw [hgam, Nat.cast_add, Nat.cast_one, Complex.Gamma_nat_eq_factorial] at hi
  rw [integral_complex_ofReal] at hi
  have hpC : (((ascPochhammer ℝ (j + 1)).eval (a + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp
  have heq : ((∫ x in Ioo (0 : ℝ) 1, x ^ j * (1 - x) ^ a : ℝ) : ℂ) =
      (j.factorial : ℂ) / (((ascPochhammer ℝ (j + 1)).eval (a + 1) : ℝ) : ℂ) := by
    calc _ = _ := hi
         _ = _ := by field_simp [hG, hpC]
  exact_mod_cast heq
private lemma limitMass_integral (β δ : ℝ) (hβ0 : 0 ≤ β) (hβ : β < 1) (j : ℕ) :
    limitMass β δ (j + 1) = ∫ u in Ioo (0 : ℝ) 1,
      u ^ j * (1 - u) ^ (δ / (1 - β)) / (1 - β * u) ^ (δ / (1 - β)) := by
  let T : ℝ → ℝ := fun u => log ((1 - β * u) / (1 - u)) / (1 - β)
  have hfitness : 0 < 1 - β := sub_pos.2 hβ
  have hbne : (1 : ℝ) ≠ β := by linarith
  have hden : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < 1 - β * u := by
    intro u hu
    nlinarith [mul_nonneg hβ0 (sub_pos.2 hu.2).le]
  have hder : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt T (1 / ((1 - u) * (1 - β * u))) (Ioo 0 1) u := by
    intro u hu
    have hy : 0 < 1 - u := sub_pos.2 hu.2
    have hd := hden u hu
    have h := (((((hasDerivAt_id u).const_mul β).const_sub 1).div
      ((hasDerivAt_id u).const_sub 1) hy.ne').log (div_ne_zero hd.ne' hy.ne')).div_const (1 - β)
    apply HasDerivAt.hasDerivWithinAt
    convert h using 1
    · rfl
    · dsimp
      field_simp [hy.ne', hd.ne', hfitness.ne']
      ring
  have himage : T '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hA : 1 < (1 - β * u) / (1 - u) := by
        rw [lt_div_iff₀ (sub_pos.2 hu.2)]
        nlinarith [mul_pos hfitness hu.1]
      exact div_pos (log_pos hA) hfitness
    · intro ht
      let E := exp ((1 - β) * t)
      have hE : 1 < E := one_lt_exp_iff.2 (mul_pos hfitness ht)
      have hEb : 0 < E - β := by linarith
      let u := (E - 1) / (E - β)
      have hu : u ∈ Ioo (0 : ℝ) 1 := by
        constructor
        · exact div_pos (by linarith) hEb
        · rw [div_lt_one hEb]
          linarith
      refine ⟨u, hu, ?_⟩
      have hratio : (1 - β * u) / (1 - u) = E := by
        dsimp [u]
        field_simp [hfitness.ne', hEb.ne']
        ring
      dsimp [T]
      rw [hratio, log_exp]
      exact mul_div_cancel_left₀ t hfitness.ne'
  rw [limitMass, ← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder]
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    have hy : 0 < 1 - u := sub_pos.2 hu.2
    have hd := hden u hu
    have hA : 0 < (1 - β * u) / (1 - u) := div_pos hd hy
    have hexp : exp ((1 - β) * T u) = (1 - β * u) / (1 - u) := by
      dsimp [T]
      rw [mul_div_cancel₀ _ hfitness.ne', exp_log hA]
    have hg : ((1 - β * u) / (1 - u) - 1) /
        ((1 - β * u) / (1 - u) - β) = u := by
      have hdA : (1 - β * u) / (1 - u) - β ≠ 0 := by
        apply ne_of_gt
        rw [sub_pos, lt_div_iff₀ hy]
        nlinarith
      apply (div_eq_iff hdA).2
      field_simp [hy.ne']
      ring
    have hp : prob 1 β (T u) (j + 1) = (1 - β * u) * (1 - u) * u ^ j := by
      simp only [prob, extinctionProb, geomRatio, hbne, ↓reduceIte, one_mul, hexp]
      rw [mul_div_assoc, hg]
    have hw : exp (-δ * T u) =
        (1 - u) ^ (δ / (1 - β)) / (1 - β * u) ^ (δ / (1 - β)) := by
      rw [← Real.div_rpow hy.le hd.le, Real.rpow_def_of_pos (div_pos hy hd)]
      dsimp [T]
      rw [log_div hy.ne' hd.ne', log_div hd.ne' hy.ne']
      congr 1
      ring
    dsimp only
    rw [abs_of_pos (one_div_pos.2 (mul_pos hy hd)), smul_eq_mul, hp, hw]
    calc _ = ((1 - u) * (1 - β * u)) / ((1 - u) * (1 - β * u)) *
        (u ^ j * (1 - u) ^ (δ / (1 - β)) / (1 - β * u) ^ (δ / (1 - β))) := by ring
         _ = _ := by rw [div_self (mul_pos hy hd).ne', one_mul]
  · intro u hu v hv huv
    have hTu : exp ((1 - β) * T u) = (1 - β * u) / (1 - u) := by
      dsimp [T]
      rw [mul_div_cancel₀ _ hfitness.ne', exp_log (div_pos (hden u hu) (sub_pos.2 hu.2))]
    have hTv : exp ((1 - β) * T v) = (1 - β * v) / (1 - v) := by
      dsimp [T]
      rw [mul_div_cancel₀ _ hfitness.ne', exp_log (div_pos (hden v hv) (sub_pos.2 hv.2))]
    have heq : (1 - β * u) / (1 - u) = (1 - β * v) / (1 - v) := by
      rw [← hTu, ← hTv, huv]
    rw [div_eq_div_iff (sub_pos.2 hu.2).ne' (sub_pos.2 hv.2).ne'] at heq
    nlinarith
private lemma choose_coeff (a : ℝ) (m : ℕ) :
    Ring.choose (a + m - 1) m = (m.factorial : ℝ)⁻¹ * (ascPochhammer ℝ m).eval a := by
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_cast, Polynomial.ascPochhammer_smeval_eq_eval, smul_eq_mul]
  congr 2
  ring

private lemma hasSum_binomial (a z : ℝ) (hz : |z| < 1) :
    HasSum (fun m : ℕ => (m.factorial : ℝ)⁻¹ * (ascPochhammer ℝ m).eval a * z ^ m)
      (1 / (1 - z) ^ a) := by
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum
    (y := z) (by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
      simpa [Real.norm_eq_abs] using hz)
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, choose_coeff, zero_add]
    using h

private lemma hasSum_kernel (β a : ℝ) (hβ0 : 0 ≤ β) (hβ : β < 1) (ha : 0 < a) (j : ℕ) :
    HasSum (fun m : ℕ => (m.factorial : ℝ)⁻¹ * (ascPochhammer ℝ m).eval a * β ^ m *
      ((j + m).factorial : ℝ) / (ascPochhammer ℝ (j + m + 1)).eval (a + 1))
      (∫ u in Ioo (0 : ℝ) 1, u ^ j * (1 - u) ^ a / (1 - β * u) ^ a) := by
  let c : ℕ → ℝ := fun m => (m.factorial : ℝ)⁻¹ * (ascPochhammer ℝ m).eval a
  let F : ℕ → ℝ → ℝ := fun m u => c m * (β * u) ^ m * u ^ j * (1 - u) ^ a
  have hc : ∀ m, 0 ≤ c m := by
    intro m
    dsimp [c]
    exact mul_nonneg (by positivity) (ascPochhammer_pos _ _ ha).le
  have hs := hasSum_binomial a β (by simpa [abs_of_nonneg hβ0] using hβ)
  have h := hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Ioo (0 : ℝ) 1)) (F := F)
    (f := fun u => u ^ j * (1 - u) ^ a / (1 - β * u) ^ a)
    (fun m _ => c m * β ^ m)
    (fun m => by dsimp [F]; fun_prop)
    (fun m => by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu0 : 0 ≤ u := hu.1.le
      have hu1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2.le
      have hcm := hc m
      have hw1 : u ^ m * u ^ j * (1 - u) ^ a ≤ 1 := by
        rw [← pow_add]
        exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hu.1.le hu.2.le)
          (rpow_nonneg hu1 a)).trans (by simpa using
            (Real.rpow_le_one hu1 (by linarith [hu.1]) ha.le))
      dsimp [F]
      rw [abs_of_nonneg (by positivity), mul_pow]
      calc _ = (c m * β ^ m) * (u ^ m * u ^ j * (1 - u) ^ a) := by ring
           _ ≤ (c m * β ^ m) * 1 := mul_le_mul_of_nonneg_left hw1 (by positivity)
           _ = c m * β ^ m := mul_one _)
    (Eventually.of_forall (fun _ => hs.summable))
    ((continuousOn_const.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hz : |β * u| < 1 := by
        rw [abs_of_nonneg (mul_nonneg hβ0 hu.1.le)]
        nlinarith [mul_nonneg hβ0 (sub_pos.2 hu.2).le]
      have hs' := (hasSum_binomial a (β * u) hz).mul_right (u ^ j * (1 - u) ^ a)
      convert hs' using 1
      · funext m
        dsimp [F, c]
        ring
      · ring)
  convert h using 1
  funext m
  dsimp [F, c]
  simp only [mul_pow]
  have heq : (fun u : ℝ => (m.factorial : ℝ)⁻¹ * (ascPochhammer ℝ m).eval a *
      (β ^ m * u ^ m) * u ^ j * (1 - u) ^ a) =
      fun u => ((m.factorial : ℝ)⁻¹ * (ascPochhammer ℝ m).eval a * β ^ m) *
        (u ^ (j + m) * (1 - u) ^ a) := by
    funext u
    rw [pow_add]
    ring
  rw [heq, integral_const_mul, beta_nat a ha (j + m)]
  ring
private lemma kernel_hypergeometric (β a : ℝ) (hβ0 : 0 ≤ β) (hβ : β < 1) (ha : 0 < a) (j : ℕ) :
    (∫ u in Ioo (0 : ℝ) 1, u ^ j * (1 - u) ^ a / (1 - β * u) ^ a) =
      (j.factorial : ℝ) / (ascPochhammer ℝ (j + 1)).eval (a + 1) *
        ordinaryHypergeometric ((j + 1 : ℕ) : ℝ) a (1 + a + (j + 1 : ℕ)) β := by
  rw [← (hasSum_kernel β a hβ0 hβ ha j).tsum_eq, ordinaryHypergeometric_eq_tsum]
  simp only [smul_eq_mul]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro m
  have hp := congrArg (Polynomial.eval (a + 1)) (ascPochhammer_mul ℝ (j + 1) m)
  simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_natCast] at hp
  have hshift : a + 1 + ((j + 1 : ℕ) : ℝ) = 1 + a + ((j + 1 : ℕ) : ℝ) := by ring
  rw [hshift] at hp
  have hindex : j + 1 + m = j + m + 1 := by omega
  rw [hindex] at hp
  have hfact := factorial_mul_ascPochhammer ℝ j m
  have hden : (ascPochhammer ℝ (j + 1)).eval (a + 1) ≠ 0 :=
    (ascPochhammer_pos _ _ (by linarith : 0 < a + 1)).ne'
  have hmden : (ascPochhammer ℝ m).eval (1 + a + ((j + 1 : ℕ) : ℝ)) ≠ 0 :=
    (ascPochhammer_pos _ _ (by positivity)).ne'
  rw [← hp, ← hfact]
  field_simp [hden, hmden]
  simp only [Nat.cast_add, Nat.cast_one]

/-- **Hypergeometric limit law for exponential-type growth.** Let `n` be a general growth
function with growth exponent `δ = lim_{t → ∞} log n_t / t > 0`, let the death rate satisfy
`0 ≤ β < 1`, and write `γ = δ / (1 - β)`. Then, as `t → ∞`,
`P(Y_t = 0) → 1 - (1 - β) ₂F₁(1, γ; 1 + γ; β)` and, for every `k ≥ 1`,
`P(Y_t = k) → δ Γ(k) / (γ + 1)_k · ₂F₁(k, γ; 1 + γ + k; β)`, where `(x)_k` is the rising
factorial and `P(Y_t = k) = clonePmf n β t k`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Corollary 1. -/
public theorem tendsto_clonePmf_hypergeometric {n : ℝ → ℝ} {β δ : ℝ}
    (hn : IsGrowthFunction n) (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ))
    (hδ0 : 0 < δ) (hβ0 : 0 ≤ β) (hβ : β < 1) :
    Tendsto (fun t => clonePmf n β t 0) atTop
        (𝓝 (1 - (1 - β) * ordinaryHypergeometric (1 : ℝ) (δ / (1 - β)) (1 + δ / (1 - β)) β)) ∧
      ∀ k : ℕ, 1 ≤ k → Tendsto (fun t => clonePmf n β t k) atTop
        (𝓝 (δ * Gamma k / (ascPochhammer ℝ k).eval (δ / (1 - β) + 1) *
          ordinaryHypergeometric (k : ℝ) (δ / (1 - β)) (1 + δ / (1 - β) + k) β))
    := by
  constructor
  · have hs : |(0 : ℝ)| < 1 := by norm_num
    have hξ : |xi β 0| < 1 := by simpa [xi, abs_of_nonneg hβ0] using hβ
    have h := ((tendsto_cloneGF_of_pos hn hδ hδ0 hβ hs).2 hξ).add_const β
    have heq : ∀ᶠ t in atTop, cloneGF n β t 0 - β + β = clonePmf n β t 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hg := (hasSum_clonePmf_mul_pow hn hβ0 hβ ht hs).tsum_eq
      rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])] at hg
      simpa using hg.symm
    have hlim := h.congr' heq
    simp only [xi, sub_zero, div_one] at hlim
    convert hlim using 1
    congr 1
    ring
  · intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hγ : 0 < δ / (1 - β) := div_pos hδ0 (sub_pos.2 hβ)
    have hmass := limitMass_integral β δ hβ0 hβ j
    rw [kernel_hypergeometric β (δ / (1 - β)) hβ0 hβ hγ j] at hmass
    have h := tendsto_clonePmf_of_pos hn hδ hδ0 hβ0 hβ (k := j + 1) (by omega)
    rw [hmass] at h
    convert h using 1
    congr 1
    rw [Nat.cast_add, Nat.cast_one, Gamma_nat_eq_factorial]
    ring

end Domains.Biology.CancerGenomics.UniversalCloneSizeTendstoClonePmfHypergeometric
