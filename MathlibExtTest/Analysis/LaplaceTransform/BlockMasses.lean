/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.LaplaceTransform.BlockMasses
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith

open Set Filter Real MeasureTheory Asymptotics
open scoped Topology

-- Jiří Lebl, Basic Analysis I, v6.3, §5.5, Exercise 5.5.6, p. 224: finite-interval integrability
-- (weaker than Riemann integrability) and an eventual absolute exponential bound give convergence
-- as the upper endpoint tends to infinity.
example {f : ℝ → ℝ} (hf : ∀ b ≥ 0, IntervalIntegrable f volume 0 b) {M a T s : ℝ}
    (hg : ∀ t ≥ T, |f t| ≤ M * exp (a * t)) (hs : a < s) :
    ∃ L : ℝ, Tendsto (fun b => ∫ t in (0 : ℝ)..b, exp (-s * t) * f t) atTop (𝓝 L) := by
  have hloc : LocallyIntegrableOn f (Ici 0) := by
    rw [locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed]
    intro K hK hcomp
    obtain ⟨b, hb⟩ := hcomp.bddAbove
    let u := max 0 b
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (le_max_left 0 b)).mp
      (hf u (le_max_left 0 b))).mono_set fun x hx => ⟨hK hx, (hb hx).trans (le_max_right _ _)⟩
  have hO : f =O[atTop] (fun t => exp (a * t)) := by
    apply IsBigO.of_bound M
    filter_upwards [eventually_ge_atTop T] with t ht
    simpa [Real.norm_eq_abs, abs_of_pos (exp_pos _)] using hg t ht
  exact ⟨_, intervalIntegral_tendsto_integral_Ioi 0
    ((integrableOn_exp_neg_mul_of_isBigO_exp hloc hO hs).mono_set Ioi_subset_Ici_self) tendsto_id⟩

-- The same open half-plane need not have the same boundary. On (n,n+1] take the constant
-- value 1/(n+2)^p: it converges at every purely imaginary frequency exactly when p > 1.
example (p : ℕ) : let f (t : ℝ) : ℂ := Complex.ofReal ((((⌈t⌉₊ : ℝ) + 1) ^ p)⁻¹)
    (∀ s : ℂ, 0 < s.re → LaplaceConvergent f s) ∧
    (∀ s : ℂ, s.re = 0 → (LaplaceConvergent f s ↔ 1 < p)) := by
  intro f
  have norm_f (t : ℝ) : ‖f t‖ = (((⌈t⌉₊ : ℝ) + 1) ^ p)⁻¹ := by
    dsimp only [f]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hbound (t : ℝ) : ‖f t‖ ≤ 1 := by
    have ht : 1 ≤ (⌈t⌉₊ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) ⌈t⌉₊]
    rw [norm_f]; exact inv_le_one_of_one_le₀ (one_le_pow₀ ht)
  have hf : LocallyIntegrableOn f (Ici 0) := by
    rw [locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed]
    intro K _ hK
    apply IntegrableOn.of_bound hK.measure_lt_top _ 1 (ae_of_all _ hbound)
    have hceil : Measurable (fun t : ℝ => ⌈t⌉₊) := Nat.ceil_mono.measurable
    exact (show Measurable f by dsimp [f]; fun_prop).aestronglyMeasurable
  have hM (n : ℕ) : (∫ t in Ioc (n : ℝ) (n + 1), ‖f t‖) = (((n : ℝ) + 2) ^ p)⁻¹ := by
    have he (t : ℝ) (ht : t ∈ Ioc (n : ℝ) (n + 1)) : ⌈t⌉₊ = n + 1 :=
      (Nat.ceil_eq_iff (by omega)).mpr (by simpa using ht)
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (((n : ℝ) + 2) ^ p)⁻¹)
      (fun t ht => by rw [norm_f, he t ht, Nat.cast_add_one]; ring_nf), setIntegral_const,
      Real.volume_real_Ioc]
    simp
  constructor
  · apply (LaplaceConvergent.halfPlane_iff_eventually_block_mass_le hf 0).mpr
    intro b hb; filter_upwards with n
    rw [hM]
    have hm : 1 ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine (inv_le_one_of_one_le₀ (one_le_pow₀ hm)).trans ?_
    exact Real.one_le_exp (by positivity)
  · intro s hs
    rw [LaplaceConvergent.iff_summable_block_masses hf s]
    simp only [hs, neg_zero, zero_mul, exp_zero, one_mul, hM]
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ p)⁻¹) 2).trans Real.summable_nat_pow_inv

-- Even very sparse exponential bursts of mass preclude convergence on an entire half-plane.
example {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0)) {a b : ℝ} (hab : a < b)
    (h : ∃ᶠ n : ℕ in atTop, exp (b * n) ≤ ∫ t in Ioc (n : ℝ) (n + 1), ‖f t‖) :
    ¬ ∀ s : ℂ, a < s.re → LaplaceConvergent f s := by
  intro hplane
  obtain ⟨r, har, hrb⟩ := exists_between hab
  have hsmall := (LaplaceConvergent.halfPlane_iff_eventually_block_mass_le hf a).mp hplane r har
  obtain ⟨n, hn, hpos, hupper⟩ := (h.and_eventually
    ((eventually_gt_atTop (0 : ℕ)).and hsmall)).exists
  have hpos' : 0 < (n : ℝ) := Nat.cast_pos.mpr hpos
  have hlt := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hrb hpos')
  exact hlt.not_ge (hn.trans hupper)
