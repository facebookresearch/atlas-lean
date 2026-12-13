/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.PoissonLinearChain

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Extended linear chain trick for Poisson event dwell times

## Main results

`Domains.Biology.Epidemiology.PoissonLinearChainTrick.meanField_iff_stageChain` relates Poisson
stage kernels, mean-field integral equations, stage trajectories and exponential downstream
survival for nonnegative locally integrable rates and inflows.

Source: P. J. Hurtado and A. S. Kirosingh, "Generalizations of the 'Linear Chain Trick':
Incorporating more flexible dwell time distributions into mean field ODE models", Journal of
Mathematical Biology 79 (2019), 1831–1883, https://doi.org/10.1007/s00285-019-01412-w;
preprint arXiv:1808.07571v1 (2018), https://doi.org/10.48550/arXiv.1808.07571, with the same
section, lemma and theorem numbering: Section 3.4, Lemma 2 and Theorem 3; Section 3.1.2,
Definition 1; Section 3.3, Corollary 1.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.PoissonLinearChainTrick

open MeasureTheory
open scoped BigOperators
open Domains.Biology.Epidemiology.PoissonLinearChain

private theorem ac_smooth_comp (f g : ℝ → ℝ) (a b : ℝ)
    (hf : ContDiff ℝ 1 f) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t => f (g t)) a b := by
  obtain ⟨C, hC⟩ := hg.exists_bound
  obtain ⟨K, hK⟩ := hf.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_Icc (-C) C) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval (fun t ht => by
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hC t ht)) hg

private theorem intensity_ac (r : ℝ → ℝ) (a b : ℝ)
    (hr : IntervalIntegrable r volume a b) :
    AbsolutelyContinuousOnInterval (fun t => intensity r t a) a b := by
  exact hr.absolutelyContinuousOnInterval_intervalIntegral (by simp)

private theorem intensity_ae_deriv (r : ℝ → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (hr : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable r volume 0 T) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi a),
      HasDerivAt (fun t => intensity r t a) (r t) t := by
  have h : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Set.Ioc a (a + n)),
      HasDerivAt (fun t => intensity r t a) (r t) t := by
    intro n
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hInt := hr (a + n) (add_nonneg ha hn)
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hInt.ae_hasDerivAt_integral] with t ht hta
    exact ht (by
      rw [Set.uIcc_of_le (add_nonneg ha hn)]
      exact ⟨ha.trans hta.1.le, hta.2⟩) a (by
      rw [Set.uIcc_of_le (add_nonneg ha hn)]
      exact ⟨ha, le_add_of_nonneg_right hn⟩)
  have hUnion : (⋃ n : ℕ, Set.Ioc a (a + n)) = Set.Ioi a := by
    ext t
    constructor
    · intro ht
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ht
      exact hn.1
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_ge (t - a)
      exact Set.mem_iUnion.mpr ⟨n, ht, by linarith⟩
  rw [← hUnion]
  exact (ae_restrict_iUnion_iff _ _).mpr h

private theorem kernel_ac (r : ℝ → ℝ) (j : ℕ) (a b : ℝ)
    (hr : IntervalIntegrable r volume a b) :
    AbsolutelyContinuousOnInterval (fun t => stageKernel r j t a) a b := by
  exact ac_smooth_comp (fun u => u ^ (j - 1) / (Nat.factorial (j - 1) : ℝ) *
    Real.exp (-u)) (fun t => intensity r t a) a b
    (by fun_prop) (intensity_ac r a b hr)

private theorem kernel_deriv_succ (r : ℝ → ℝ) (n : ℕ) (a t : ℝ)
    (h : HasDerivAt (fun t => intensity r t a) (r t) t) :
    HasDerivAt (fun t => stageKernel r (n + 2) t a)
      (r t * (stageKernel r (n + 1) t a - stageKernel r (n + 2) t a)) t := by
  have hd := ((h.pow (n + 1)).div_const (Nat.factorial (n + 1) : ℝ)).mul h.neg.exp
  change HasDerivAt (fun t => intensity r t a ^ (n + 1) /
    (Nat.factorial (n + 1) : ℝ) * Real.exp (-intensity r t a))
    (r t * (intensity r t a ^ n / (Nat.factorial n : ℝ) * Real.exp (-intensity r t a) -
      intensity r t a ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) *
        Real.exp (-intensity r t a))) t
  simp only [Pi.pow_apply, Pi.neg_apply, Nat.add_sub_cancel] at hd
  convert hd using 1
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hf : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem kernel_solutions (r : ℝ → ℝ)
    (hr : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable r volume 0 T) (a : ℝ) (ha : 0 ≤ a) :
    ODESolution (fun t => stageKernel r 1 t a)
      (fun t => -r t * stageKernel r 1 t a) a 1 ∧
    ∀ j : ℕ, 2 ≤ j →
      ODESolution (fun t => stageKernel r j t a)
        (fun t => r t * (stageKernel r (j - 1) t a - stageKernel r j t a)) a 0 := by
  have hac (j : ℕ) (T : ℝ) (hT : a ≤ T) :
      AbsolutelyContinuousOnInterval (fun t => stageKernel r j t a) a T := by
    apply kernel_ac
    exact (hr T (ha.trans hT)).mono_set (by
      rw [Set.uIcc_of_le (ha.trans hT)]
      exact Set.uIcc_subset_Icc ⟨ha, hT⟩ ⟨ha.trans hT, le_rfl⟩)
  constructor
  · refine ⟨by simp [stageKernel, intensity], hac 1, ?_⟩
    filter_upwards [intensity_ae_deriv r a ha hr] with t ht
    simpa [stageKernel, mul_comm] using ht.neg.exp
  · intro j hj
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
    refine ⟨by simp [stageKernel, intensity], hac (2 + n), ?_⟩
    filter_upwards [intensity_ae_deriv r a ha hr] with t ht
    simpa [Nat.add_comm] using kernel_deriv_succ r n a t ht

private noncomputable def factorFormula (r f : ℝ → ℝ) (b t : ℝ) : ℝ :=
  Real.exp (-intensity r t 0) *
    (b + ∫ s in 0..t, f s * Real.exp (intensity r s 0))

private theorem factor_solution (r f : ℝ → ℝ) (b : ℝ)
    (hr : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable r volume 0 T)
    (hf : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable f volume 0 T) :
    ODESolution (factorFormula r f b)
      (fun t => f t - r t * factorFormula r f b t) 0 b := by
  have hweight (T : ℝ) (hT : 0 ≤ T) :
      IntervalIntegrable (fun s => f s * Real.exp (intensity r s 0)) volume 0 T := by
    exact (hf T hT).mul_continuousOn
      ((ac_smooth_comp Real.exp (fun s => intensity r s 0) 0 T
        (by fun_prop) (intensity_ac r 0 T (hr T hT))).continuousOn)
  refine ⟨by simp [factorFormula, intensity], ?_, ?_⟩
  · intro T hT
    have he : AbsolutelyContinuousOnInterval (fun t => Real.exp (-intensity r t 0)) 0 T :=
      ac_smooth_comp (fun u => Real.exp (-u)) (fun t => intensity r t 0) 0 T
        (by fun_prop) (intensity_ac r 0 T (hr T hT))
    have hb : AbsolutelyContinuousOnInterval (fun _ : ℝ => b) 0 T :=
      (LipschitzWith.const b).lipschitzOnWith.absolutelyContinuousOnInterval
    exact he.mul (hb.add ((hweight T hT).absolutelyContinuousOnInterval_intervalIntegral
      (by simp)))
  · filter_upwards [intensity_ae_deriv r 0 le_rfl hr,
      intensity_ae_deriv (fun s => f s * Real.exp (intensity r s 0)) 0 le_rfl hweight]
      with t ht hp
    have hd := ht.neg.exp.mul (hp.const_add b)
    convert hd using 1
    · rfl
    · dsimp [factorFormula, intensity]
      have he : Real.exp (-intensity r t 0) * Real.exp (intensity r t 0) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      dsimp [intensity] at he
      linear_combination -(f t) * he

private theorem scalar_unique (r f y w : ℝ → ℝ) (b : ℝ)
    (hr : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable r volume 0 T)
    (hy : ODESolution y (fun t => f t - r t * y t) 0 b)
    (hw : ODESolution w (fun t => f t - r t * w t) 0 b) :
    ∀ t : ℝ, 0 ≤ t → y t = w t := by
  intro T hT
  let d := fun t => Real.exp (intensity r t 0) * (y t - w t)
  have he : AbsolutelyContinuousOnInterval (fun t => Real.exp (intensity r t 0)) 0 T :=
    ac_smooth_comp Real.exp (fun t => intensity r t 0) 0 T (by fun_prop)
      (intensity_ac r 0 T (hr T hT))
  have hd : AbsolutelyContinuousOnInterval d 0 T := he.mul ((hy.2.1 T hT).sub (hw.2.1 T hT))
  have hy' := (ae_restrict_iff' measurableSet_Ioi).mp hy.2.2
  have hw' := (ae_restrict_iff' measurableSet_Ioi).mp hw.2.2
  have hd' : ∀ᵐ t ∂volume, t ∈ Set.uIcc 0 T → HasDerivAt d 0 t := by
    filter_upwards [hy', hw', (hr T hT).ae_hasDerivAt_integral, volume.ae_ne 0]
      with t ht hw hp ht0 hmem
    have hmem' : t ∈ Set.Icc 0 T := by rwa [Set.uIcc_of_le hT] at hmem
    have hpos : 0 < t := lt_of_le_of_ne hmem'.1 ht0.symm
    have h := (hp hmem 0 (by simp)).exp.mul ((ht hpos).sub (hw hpos))
    exact h.congr_deriv (by dsimp; ring)
  obtain ⟨C, hC⟩ := hd.const_of_ae_hasDerivAt_zero hd'
  have h0 := hC 0 (by simp)
  have hEnd := hC T (by simp)
  have hzero : d T = 0 := by
    rw [hEnd, ← h0]
    simp [d, hy.1, hw.1]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (Real.exp_ne_zero _))

private theorem factor_eq_convolution (r f : ℝ → ℝ) (b t : ℝ) (ht : 0 ≤ t)
    (hr : IntervalIntegrable r volume 0 t) :
    factorFormula r f b t = b * Real.exp (-intensity r t 0) +
      ∫ s in 0..t, f s * Real.exp (-intensity r t s) := by
  rw [factorFormula, mul_add, mul_comm _ b, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Set.Icc 0 t := by rwa [Set.uIcc_of_le ht] at hs
  have hsInt : IntervalIntegrable r volume 0 s :=
    hr.mono_set (by
      rw [Set.uIcc_of_le ht]
      exact Set.uIcc_subset_Icc ⟨le_rfl, ht⟩ hs')
  have hsplit := intervalIntegral.integral_interval_sub_left hr hsInt
  change intensity r t 0 - intensity r s 0 = intensity r t s at hsplit
  dsimp only
  rw [← hsplit, neg_sub, Real.exp_sub, Real.exp_neg]
  ring

private theorem scalar_iff (r f y : ℝ → ℝ) (b : ℝ)
    (hr : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable r volume 0 T)
    (hf : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable f volume 0 T) :
    ODESolution y (fun t => f t - r t * y t) 0 b ↔
      ∀ t : ℝ, 0 ≤ t →
        IntervalIntegrable (fun s => f s * Real.exp (-intensity r t s)) volume 0 t ∧
        y t = b * Real.exp (-intensity r t 0) +
          ∫ s in 0..t, f s * Real.exp (-intensity r t s) := by
  have hw := factor_solution r f b hr hf
  have hInt (t : ℝ) (ht : 0 ≤ t) :
      IntervalIntegrable (fun s => f s * Real.exp (-intensity r t s)) volume 0 t := by
    apply (hf t ht).mul_continuousOn
    have hM := (intensity_ac r 0 t (hr t ht)).continuousOn
    have hEq : Set.EqOn (fun s => Real.exp (intensity r s 0 - intensity r t 0))
        (fun s => Real.exp (-intensity r t s)) (Set.uIcc 0 t) := by
      intro s hs
      have hs' : s ∈ Set.Icc 0 t := by rwa [Set.uIcc_of_le ht] at hs
      have hsInt := (hr t ht).mono_set
        (Set.uIcc_of_le ht ▸ Set.uIcc_subset_Icc ⟨le_rfl, ht⟩ hs')
      have hsplit := intervalIntegral.integral_interval_sub_left (hr t ht) hsInt
      change intensity r t 0 - intensity r s 0 = intensity r t s at hsplit
      dsimp only
      rw [← hsplit, neg_sub]
    exact (Real.continuous_exp.comp_continuousOn (hM.sub continuousOn_const)).congr hEq.symm
  constructor
  · intro hy t ht
    exact ⟨hInt t ht, (scalar_unique r f y (factorFormula r f b) b hr hy hw t ht).trans
      (factor_eq_convolution r f b t ht (hr t ht))⟩
  · intro hy
    have hEq (t : ℝ) (ht : 0 ≤ t) : factorFormula r f b t = y t :=
      (factor_eq_convolution r f b t ht (hr t ht)).trans (hy t ht).2.symm
    refine ⟨by rw [← hEq 0 le_rfl]; exact hw.1, ?_, ?_⟩
    · intro T hT
      apply (hw.2.1 T hT).congr
      intro t ht
      rw [Set.uIcc_of_le hT] at ht
      exact hEq t ht.1
    · filter_upwards [hw.2.2, ae_restrict_mem measurableSet_Ioi] with t ht htpos
      rw [← hEq t htpos.le]
      exact ht.congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds htpos] with s hs
        exact (hEq s hs.le).symm)

private theorem downstream_iff_ode (r IX IY : ℝ → ℝ) (SY : ℝ → ℝ → ℝ)
    (k : ℕ) (x₀ y₀ : ℝ) (y μ : ℝ → ℝ) (hk : 1 ≤ k)
    (hr : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable r volume 0 T)
    (hIY : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable IY volume 0 T)
    (hμ : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable μ volume 0 T)
    (hSY : ∀ τ t : ℝ, 0 ≤ τ → τ ≤ t → SY t τ = Real.exp (-intensity μ t τ))
    (z : ℕ → ℝ → ℝ) (hz : StageChain r IX k x₀ z) :
    Downstream r IY SY k y₀ z y ↔
      ODESolution y (fun t => IY t + r t * z k t - μ t * y t) 0 y₀ := by
  have hkac (T : ℝ) (hT : 0 ≤ T) : AbsolutelyContinuousOnInterval (z k) 0 T := by
    rcases hk.eq_or_lt with heq | hlt
    · rw [← heq]
      exact hz.1.2.1 T hT
    · exact (hz.2 k hlt le_rfl).2.1 T hT
  have hf (T : ℝ) (hT : 0 ≤ T) :
      IntervalIntegrable (fun t => IY t + r t * z k t) volume 0 T :=
    (hIY T hT).add ((hr T hT).mul_continuousOn (hkac T hT).continuousOn)
  rw [scalar_iff μ (fun t => IY t + r t * z k t) y y₀ hμ hf]
  unfold Downstream
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  have hEq : Set.EqOn (fun τ => (IY τ + r τ * z k τ) * SY t τ)
      (fun τ => (IY τ + r τ * z k τ) * Real.exp (-intensity μ t τ)) (Set.uIcc 0 t) := by
    intro τ hτ
    rw [Set.uIcc_of_le ht] at hτ
    dsimp only
    rw [hSY τ t hτ.1 hτ.2]
  rw [intervalIntegrable_congr (hEq.mono Set.uIoc_subset_uIcc),
    intervalIntegral.integral_congr hEq,
    hSY 0 t le_rfl ht]

private noncomputable def polyConv (r f : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ s in 0..t, f s * (intensity r t 0 - intensity r s 0) ^ n

private theorem poly_integrable (r f : ℝ → ℝ) (n : ℕ) (t : ℝ)
    (hr : IntervalIntegrable r volume 0 t) (hf : IntervalIntegrable f volume 0 t) :
    IntervalIntegrable (fun s => f s * (intensity r t 0 - intensity r s 0) ^ n)
      volume 0 t := by
  exact hf.mul_continuousOn
    ((continuousOn_const.sub (intensity_ac r 0 t hr).continuousOn).pow n)

private theorem poly_succ (r f : ℝ → ℝ) (n : ℕ) (t : ℝ)
    (hr : IntervalIntegrable r volume 0 t) (hf : IntervalIntegrable f volume 0 t) :
    polyConv r f (n + 1) t = intensity r t 0 * polyConv r f n t -
      polyConv r (fun s => f s * intensity r s 0) n t := by
  have hfm := hf.mul_continuousOn (intensity_ac r 0 t hr).continuousOn
  have h1 := poly_integrable r f n t hr hf
  have h2 := poly_integrable r (fun s => f s * intensity r s 0) n t hr hfm
  rw [polyConv, polyConv, polyConv, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (h1.const_mul _) h2]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [pow_succ]
  ring

private theorem poly_regular (r : ℝ → ℝ)
    (hr : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable r volume 0 T) (n : ℕ) :
    ∀ f : ℝ → ℝ, (∀ T : ℝ, 0 ≤ T → IntervalIntegrable f volume 0 T) →
      (∀ T : ℝ, 0 ≤ T → AbsolutelyContinuousOnInterval (polyConv r f n) 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioi 0),
        HasDerivAt (polyConv r f n)
          (if n = 0 then f t else (n : ℝ) * r t * polyConv r f (n - 1) t) t) := by
  induction n with
  | zero =>
    intro f hf
    have hzero : polyConv r f 0 = fun t => intensity f t 0 := by
      funext t
      simp [polyConv, intensity]
    rw [hzero]
    constructor
    · intro T hT
      exact intensity_ac f 0 T (hf T hT)
    · simpa only [↓reduceIte] using intensity_ae_deriv f 0 le_rfl hf
  | succ n ih =>
    intro f hf
    have hfm (T : ℝ) (hT : 0 ≤ T) :
        IntervalIntegrable (fun s => f s * intensity r s 0) volume 0 T :=
      (hf T hT).mul_continuousOn (intensity_ac r 0 T (hr T hT)).continuousOn
    obtain ⟨hac, hae⟩ := ih f hf
    obtain ⟨hacm, haem⟩ := ih (fun s => f s * intensity r s 0) hfm
    have hEq (t : ℝ) (ht : 0 ≤ t) := poly_succ r f n t (hr t ht) (hf t ht)
    constructor
    · intro T hT
      apply (((intensity_ac r 0 T (hr T hT)).mul (hac T hT)).sub (hacm T hT)).congr
      intro t ht
      rw [Set.uIcc_of_le hT] at ht
      exact (hEq t ht.1).symm
    · filter_upwards [intensity_ae_deriv r 0 le_rfl hr, hae, haem,
        ae_restrict_mem measurableSet_Ioi] with t ht hq hqm hpos
      have hd := (ht.mul hq).sub hqm
      have hevent : (fun t => intensity r t 0 * polyConv r f n t -
          polyConv r (fun s => f s * intensity r s 0) n t) =ᶠ[nhds t]
          polyConv r f (n + 1) := by
        filter_upwards [Ioi_mem_nhds hpos] with s hs
        exact (hEq s hs.le).symm
      have hd' := hd.congr_of_eventuallyEq hevent.symm
      apply hd'.congr_deriv
      cases n with
      | zero => simp; ring
      | succ n =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
          Nat.cast_add, Nat.cast_one]
        have hrec := poly_succ r f n t (hr t hpos.le) (hf t hpos.le)
        linear_combination -((n : ℝ) + 1) * r t * hrec

private theorem kernel_entry_eq (r : ℝ → ℝ) (j : ℕ) (t s : ℝ)
    (ht : 0 ≤ t) (hs : s ∈ Set.Icc 0 t) (hr : IntervalIntegrable r volume 0 t) :
    stageKernel r j t s = Real.exp (-intensity r t 0) *
      (Real.exp (intensity r s 0) * (intensity r t 0 - intensity r s 0) ^ (j - 1)) /
        (Nat.factorial (j - 1) : ℝ) := by
  have hsInt := hr.mono_set
    (Set.uIcc_of_le ht ▸ Set.uIcc_subset_Icc ⟨le_rfl, ht⟩ hs)
  have hsplit := intervalIntegral.integral_interval_sub_left hr hsInt
  change intensity r t 0 - intensity r s 0 = intensity r t s at hsplit
  rw [stageKernel, ← hsplit, neg_sub, Real.exp_sub, Real.exp_neg]
  ring

private theorem stage_integrable (r IX : ℝ → ℝ) (j : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (hr : IntervalIntegrable r volume 0 t) (hIX : IntervalIntegrable IX volume 0 t) :
    IntervalIntegrable (fun s => IX s * stageKernel r j t s) volume 0 t := by
  apply hIX.mul_continuousOn
  have hM := (intensity_ac r 0 t hr).continuousOn
  have hC : ContinuousOn (fun s => Real.exp (-intensity r t 0) *
      (Real.exp (intensity r s 0) * (intensity r t 0 - intensity r s 0) ^ (j - 1)) /
        (Nat.factorial (j - 1) : ℝ)) (Set.uIcc 0 t) := by fun_prop
  apply hC.congr
  intro s hs
  rw [Set.uIcc_of_le ht] at hs
  exact kernel_entry_eq r j t s ht hs hr

private noncomputable def stageAmount (r IX : ℝ → ℝ) (x₀ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  x₀ * stageKernel r j t 0 + ∫ s in 0..t, IX s * stageKernel r j t s

private theorem stage_factored (r IX : ℝ → ℝ) (x₀ : ℝ) (j : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (hr : IntervalIntegrable r volume 0 t) :
    stageAmount r IX x₀ j t = Real.exp (-intensity r t 0) *
      (x₀ * intensity r t 0 ^ (j - 1) +
        polyConv r (fun s => IX s * Real.exp (intensity r s 0)) (j - 1) t) /
          (Nat.factorial (j - 1) : ℝ) := by
  have hInt : (∫ s in 0..t, IX s * stageKernel r j t s) =
      Real.exp (-intensity r t 0) / (Nat.factorial (j - 1) : ℝ) *
        polyConv r (fun s => IX s * Real.exp (intensity r s 0)) (j - 1) t := by
    rw [polyConv, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    dsimp only
    rw [kernel_entry_eq r j t s ht hs hr]
    ring
  rw [stageAmount, hInt, stageKernel]
  ring

private theorem stage_solutions (r IX : ℝ → ℝ) (x₀ : ℝ)
    (hr : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable r volume 0 T)
    (hIX : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable IX volume 0 T) (n : ℕ) :
    ODESolution (stageAmount r IX x₀ (n + 1))
      (fun t => if n = 0 then IX t - r t * stageAmount r IX x₀ (n + 1) t
        else r t * (stageAmount r IX x₀ n t - stageAmount r IX x₀ (n + 1) t))
      0 (if n = 0 then x₀ else 0) := by
  let f := fun s => IX s * Real.exp (intensity r s 0)
  have hf (T : ℝ) (hT : 0 ≤ T) : IntervalIntegrable f volume 0 T :=
    (hIX T hT).mul_continuousOn ((ac_smooth_comp Real.exp
      (fun s => intensity r s 0) 0 T (by fun_prop)
        (intensity_ac r 0 T (hr T hT))).continuousOn)
  obtain ⟨hac, hae⟩ := poly_regular r hr n f hf
  let w := fun t => Real.exp (-intensity r t 0) *
    (x₀ * intensity r t 0 ^ n + polyConv r f n t) / (Nat.factorial n : ℝ)
  have hEq (t : ℝ) (ht : 0 ≤ t) : w t = stageAmount r IX x₀ (n + 1) t := by
    simpa only [Nat.add_sub_cancel] using (stage_factored r IX x₀ (n + 1) t ht (hr t ht)).symm
  refine ⟨?_, ?_, ?_⟩
  · cases n <;> simp [stageAmount, stageKernel, intensity]
  · intro T hT
    have hM := intensity_ac r 0 T (hr T hT)
    have hpow := ac_smooth_comp (fun u : ℝ => u ^ n) (fun t => intensity r t 0)
      0 T (by fun_prop) hM
    have he := ac_smooth_comp (fun u : ℝ => Real.exp (-u)) (fun t => intensity r t 0)
      0 T (by fun_prop) hM
    have hw : AbsolutelyContinuousOnInterval w 0 T := by
      simpa only [w, div_eq_mul_inv, mul_comm _ (Nat.factorial n : ℝ)⁻¹,
        Pi.mul_apply, Pi.add_apply] using
        (he.mul ((hpow.const_mul x₀).add (hac T hT))).const_mul (Nat.factorial n : ℝ)⁻¹
    apply hw.congr
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    exact hEq t ht.1
  · filter_upwards [intensity_ae_deriv r 0 le_rfl hr, hae,
      ae_restrict_mem measurableSet_Ioi] with t hM hQ hpos
    have hd := (hM.neg.exp.mul (((hM.pow n).const_mul x₀).add hQ)).div_const
      (Nat.factorial n : ℝ)
    have hevent : w =ᶠ[nhds t] stageAmount r IX x₀ (n + 1) := by
      filter_upwards [Ioi_mem_nhds hpos] with s hs
      exact hEq s hs.le
    have hd' := hd.congr_of_eventuallyEq hevent.symm
    apply hd'.congr_deriv
    rw [← hEq t hpos.le]
    cases n with
    | zero =>
      simp only [↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        Nat.cast_zero, zero_mul, mul_zero, zero_add]
      dsimp [w, f]
      have he : Real.exp (-intensity r t 0) * Real.exp (intensity r t 0) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linear_combination IX t * he
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [stage_factored r IX x₀ (n + 1) t hpos.le (hr t hpos.le)]
      dsimp [w]
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      have hfac : (Nat.factorial n : ℝ) ≠ 0 := by positivity
      field_simp
      ring

private theorem canonical_chain (r IX : ℝ → ℝ) (k : ℕ) (x₀ : ℝ)
    (hr : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable r volume 0 T)
    (hIX : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable IX volume 0 T) :
    StageChain r IX k x₀ (stageAmount r IX x₀) := by
  constructor
  · simpa only [↓reduceIte] using stage_solutions r IX x₀ hr hIX 0
  · intro j hj _
    have h0 : j - 1 ≠ 0 := by omega
    have h1 : j - 1 + 1 = j := by omega
    simpa only [h0, ↓reduceIte, h1] using stage_solutions r IX x₀ hr hIX (j - 1)

private theorem chain_unique (r IX : ℝ → ℝ) (k : ℕ) (x₀ : ℝ)
    (hr : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable r volume 0 T)
    (hIX : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable IX volume 0 T)
    (z : ℕ → ℝ → ℝ) (hz : StageChain r IX k x₀ z) :
    ∀ j : ℕ, 1 ≤ j → j ≤ k → ∀ t : ℝ, 0 ≤ t → z j t = stageAmount r IX x₀ j t := by
  have hc := canonical_chain r IX k x₀ hr hIX
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj hjk
    rcases hj.eq_or_lt with h1 | h2
    · rw [← h1]
      exact scalar_unique r IX (z 1) (stageAmount r IX x₀ 1) x₀ hr hz.1 hc.1
    · have hj2 : 2 ≤ j := h2
      have hprev (t : ℝ) (ht : 0 ≤ t) : z (j - 1) t = stageAmount r IX x₀ (j - 1) t :=
        ih (j - 1) (by omega) (by omega) (by omega) t ht
      let f := fun t => r t * z (j - 1) t
      have hzj : ODESolution (z j) (fun t => f t - r t * z j t) 0 0 := by
        simpa only [f, mul_sub] using hz.2 j hj2 hjk
      have hcj := hc.2 j hj2 hjk
      have hw : ODESolution (stageAmount r IX x₀ j)
          (fun t => f t - r t * stageAmount r IX x₀ j t) 0 0 := by
        refine ⟨hcj.1, hcj.2.1, ?_⟩
        filter_upwards [hcj.2.2, ae_restrict_mem measurableSet_Ioi] with t ht hpos
        simpa only [f, hprev t hpos.le, mul_sub] using ht
      exact scalar_unique r f (z j) (stageAmount r IX x₀ j) 0 hr hzj hw

private theorem kernel_nonneg (r : ℝ → ℝ) (j : ℕ) (t s : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hr : ∀ t : ℝ, 0 ≤ t → 0 ≤ r t) :
    0 ≤ stageKernel r j t s := by
  have hI : 0 ≤ intensity r t s :=
    intervalIntegral.integral_nonneg hst (fun u hu => hr u (hs.trans hu.1))
  exact mul_nonneg (div_nonneg (pow_nonneg hI _) (Nat.cast_nonneg _)) (Real.exp_pos _).le

private theorem stage_nonneg (r IX : ℝ → ℝ) (x₀ : ℝ) (j : ℕ) (t : ℝ)
    (hx₀ : 0 ≤ x₀) (ht : 0 ≤ t)
    (hr : ∀ t : ℝ, 0 ≤ t → 0 ≤ r t) (hIX : ∀ t : ℝ, 0 ≤ t → 0 ≤ IX t) :
    0 ≤ stageAmount r IX x₀ j t := by
  apply add_nonneg (mul_nonneg hx₀ (kernel_nonneg r j t 0 le_rfl ht hr))
  exact intervalIntegral.integral_nonneg ht (fun s hs =>
    mul_nonneg (hIX s hs.1) (kernel_nonneg r j t s hs.1 hs.2 hr))

private theorem outflow_formula (r IX : ℝ → ℝ) (k : ℕ) (x₀ t : ℝ) :
    r t * stageAmount r IX x₀ k t = x₀ * eventDensity r k t 0 +
      ∫ s in 0..t, IX s * eventDensity r k t s := by
  rw [stageAmount, mul_add]
  congr 1
  · dsimp [eventDensity]
    ring
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp [eventDensity]
    ring

private theorem sum_stage (r IX : ℝ → ℝ) (k : ℕ) (x₀ t : ℝ) (ht : 0 ≤ t)
    (hr : IntervalIntegrable r volume 0 t) (hIX : IntervalIntegrable IX volume 0 t) :
    (∑ j ∈ Finset.Icc 1 k, stageAmount r IX x₀ j t) =
      x₀ * survival r k t 0 + ∫ s in 0..t, IX s * survival r k t s := by
  simp only [stageAmount, survival, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact (intervalIntegral.integral_finsetSum (fun j _ =>
    stage_integrable r IX j t ht hr hIX)).symm

private theorem meanField_equiv (r IX IY : ℝ → ℝ) (SY : ℝ → ℝ → ℝ)
    (k : ℕ) (x₀ y₀ : ℝ) (x y : ℝ → ℝ) (hk : 1 ≤ k)
    (hr : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable r volume 0 T)
    (hIX : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable IX volume 0 T) :
    MeanField r IX IY SY k x₀ y₀ x y ↔
      ∃ z : ℕ → ℝ → ℝ, StageChain r IX k x₀ z ∧
        (∀ t : ℝ, 0 ≤ t → x t = ∑ j ∈ Finset.Icc 1 k, z j t) ∧
        Downstream r IY SY k y₀ z y := by
  have hOut (t : ℝ) := outflow_formula r IX k x₀ t
  constructor
  · intro h
    refine ⟨stageAmount r IX x₀, canonical_chain r IX k x₀ hr hIX, ?_, ?_⟩
    · intro t ht
      exact (h t ht).2.2.2.1.trans (sum_stage r IX k x₀ t ht (hr t ht) (hIX t ht)).symm
    · intro t ht
      constructor
      · simpa only [hOut, ← add_assoc] using (h t ht).2.2.1
      · simpa only [hOut, ← add_assoc] using (h t ht).2.2.2.2
  · rintro ⟨z, hz, hx, hy⟩
    have hEq := chain_unique r IX k x₀ hr hIX z hz
    intro t ht
    have hst (j : ℕ) : IntervalIntegrable (fun s => IX s * stageKernel r j t s) volume 0 t :=
      stage_integrable r IX j t ht (hr t ht) (hIX t ht)
    have hevent : IntervalIntegrable (fun s => IX s * eventDensity r k t s) volume 0 t := by
      simpa only [eventDensity, mul_left_comm] using (hst k).const_mul (r t)
    have hsurv : IntervalIntegrable (fun s => IX s * survival r k t s) volume 0 t := by
      convert IntervalIntegrable.sum (Finset.Icc 1 k) (fun j _ => hst j) using 1
      funext s
      simp only [survival, Finset.mul_sum, Finset.sum_apply]
    have hYEq : Set.EqOn (fun τ => (IY τ + r τ * z k τ) * SY t τ)
        (fun τ => (IY τ + x₀ * eventDensity r k τ 0 +
          ∫ s in 0..τ, IX s * eventDensity r k τ s) * SY t τ) (Set.uIcc 0 t) := by
      intro τ hτ
      rw [Set.uIcc_of_le ht] at hτ
      dsimp only
      rw [hEq k hk le_rfl τ hτ.1, hOut]
      ring
    refine ⟨hevent, hsurv,
      (intervalIntegrable_congr (hYEq.mono Set.uIoc_subset_uIcc)).mp (hy t ht).1, ?_, ?_⟩
    · rw [hx t ht]
      calc
        (∑ j ∈ Finset.Icc 1 k, z j t) = ∑ j ∈ Finset.Icc 1 k, stageAmount r IX x₀ j t :=
          Finset.sum_congr rfl (fun j hj => hEq j (Finset.mem_Icc.mp hj).1
            (Finset.mem_Icc.mp hj).2 t ht)
        _ = _ := sum_stage r IX k x₀ t ht (hr t ht) (hIX t ht)
    · exact (hy t ht).2.trans (congrArg (fun v => y₀ * SY t 0 + v)
        (intervalIntegral.integral_congr hYEq))

/-- **Extended linear chain trick.** For `k ≥ 1`, initial amounts `x₀, y₀ ≥ 0`, and
nonnegative, locally integrable rates and inflows, the Poisson `k`-th event mean-field
equations are equivalent to a `k`-stage chain whose sum is X and whose last-stage outflow
enters Y. Every chain has the explicit stage amounts
`z j t = x₀ * stageKernel r j t 0 + ∫ s in 0..t, IX s * stageKernel r j t s`, and
`0 ≤ z j t`. The Poisson weights obey the same chain relations starting from their diagonal
values. If Y's survival is `exp (-∫ μ)` for a nonnegative, locally integrable departure rate
`μ`, its equation is equivalent to `y' = IY + r * z k - μ * y` with `y 0 = y₀`.

Integrability is on every finite forward-time interval; differential equations hold almost
everywhere for locally absolutely continuous trajectories. No continuity of the rates or
eventual occurrence of the `k`-th event is assumed. The Y survival kernel is measurable in
entry time, takes values in `[0, 1]`, starts at one and is nonincreasing in observation time.

Source: P. J. Hurtado and A. S. Kirosingh, "Generalizations of the 'Linear Chain Trick':
Incorporating more flexible dwell time distributions into mean field ODE models", Journal of
Mathematical Biology 79 (2019), 1831–1883, https://doi.org/10.1007/s00285-019-01412-w;
preprint arXiv:1808.07571v1 (2018), https://doi.org/10.48550/arXiv.1808.07571, with the same
section, lemma and theorem numbering: Section 3.4, Lemma 2 and Theorem 3; Section 3.1.2,
Definition 1; Section 3.3, Corollary 1. -/
public theorem meanField_iff_stageChain
    (r IX IY : ℝ → ℝ) (SY : ℝ → ℝ → ℝ) (k : ℕ) (x₀ y₀ : ℝ)
    (x y : ℝ → ℝ) (hk : 1 ≤ k) (hx₀ : 0 ≤ x₀) (hy₀ : 0 ≤ y₀)
    (hr : ∀ t : ℝ, 0 ≤ t → 0 ≤ r t)
    (hIX : ∀ t : ℝ, 0 ≤ t → 0 ≤ IX t)
    (hIY : ∀ t : ℝ, 0 ≤ t → 0 ≤ IY t)
    (hrInt : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable r volume 0 T)
    (hIXInt : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable IX volume 0 T)
    (hIYInt : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable IY volume 0 T)
    (hSYMeas : ∀ t : ℝ, 0 ≤ t →
      AEStronglyMeasurable (SY t) (volume.restrict (Set.Icc 0 t)))
    (hSYBounds : ∀ τ t : ℝ, 0 ≤ τ → τ ≤ t → 0 ≤ SY t τ ∧ SY t τ ≤ 1)
    (hSYDiag : ∀ τ : ℝ, 0 ≤ τ → SY τ τ = 1)
    (hSYMono : ∀ τ : ℝ, 0 ≤ τ → AntitoneOn (fun t => SY t τ) (Set.Ici τ)) :
    (∀ τ : ℝ, 0 ≤ τ →
      ODESolution (fun t => stageKernel r 1 t τ)
        (fun t => -r t * stageKernel r 1 t τ) τ 1 ∧
      ∀ j : ℕ, 2 ≤ j →
        ODESolution (fun t => stageKernel r j t τ)
          (fun t => r t * (stageKernel r (j - 1) t τ - stageKernel r j t τ)) τ 0) ∧
    (MeanField r IX IY SY k x₀ y₀ x y ↔
      ∃ z : ℕ → ℝ → ℝ, StageChain r IX k x₀ z ∧
        (∀ t : ℝ, 0 ≤ t → x t = ∑ j ∈ Finset.Icc 1 k, z j t) ∧
        Downstream r IY SY k y₀ z y) ∧
    (∀ z : ℕ → ℝ → ℝ, StageChain r IX k x₀ z →
      ∀ j : ℕ, 1 ≤ j → j ≤ k → ∀ t : ℝ, 0 ≤ t →
        IntervalIntegrable (fun s => IX s * stageKernel r j t s) volume 0 t ∧
        z j t = x₀ * stageKernel r j t 0 + ∫ s in 0..t, IX s * stageKernel r j t s ∧
        0 ≤ z j t) ∧
    (∀ μ : ℝ → ℝ,
      (∀ t : ℝ, 0 ≤ t → 0 ≤ μ t) →
      (∀ T : ℝ, 0 ≤ T → IntervalIntegrable μ volume 0 T) →
      (∀ τ t : ℝ, 0 ≤ τ → τ ≤ t → SY t τ = Real.exp (-intensity μ t τ)) →
      ∀ z : ℕ → ℝ → ℝ, StageChain r IX k x₀ z →
        (Downstream r IY SY k y₀ z y ↔
          ODESolution y (fun t => IY t + r t * z k t - μ t * y t) 0 y₀)) := by
  have _ := hy₀
  have _ := hIY
  have _ := hSYMeas
  have _ := hSYBounds
  have _ := hSYDiag
  have _ := hSYMono
  refine ⟨kernel_solutions r hrInt,
    meanField_equiv r IX IY SY k x₀ y₀ x y hk hrInt hIXInt, ?_, ?_⟩
  · intro z hz j hj hjk t ht
    refine ⟨stage_integrable r IX j t ht (hrInt t ht) (hIXInt t ht), ?_, ?_⟩
    · exact chain_unique r IX k x₀ hrInt hIXInt z hz j hj hjk t ht
    · rw [chain_unique r IX k x₀ hrInt hIXInt z hz j hj hjk t ht]
      exact stage_nonneg r IX x₀ j t hx₀ ht hr hIX
  · intro μ _ hμInt hSY z hz
    exact downstream_iff_ode r IX IY SY k x₀ y₀ y μ hk hrInt hIYInt hμInt hSY z hz

end Domains.Biology.Epidemiology.PoissonLinearChainTrick
