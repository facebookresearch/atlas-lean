/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp

/-! # Entire functions real on several lines through the origin -/

public section

open Filter Set
open scoped Topology

namespace Complex

private lemma leading_im_on_line {h G : ℂ → ℂ} {n : ℕ} (hG : ContinuousAt G 0)
    (he : ∀ᶠ z in 𝓝 0, h z = z ^ n * G z) (u : ℂ)
    (hr : ∀ t : ℝ, (h (u * t)).im = 0) : (u ^ n * G 0).im = 0 := by
  have hp : Tendsto (fun t : ℝ => u * t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => u * t) := continuous_const.mul continuous_ofReal
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht := continuous_im.continuousAt.tendsto.comp ((hG.tendsto.comp hp).const_mul (u ^ n))
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [hp.eventually he, self_mem_nhdsWithin] with t hfact (ht₀ : t ≠ 0)
  have hid : h (u * t) = (t ^ n : ℝ) * (u ^ n * G (u * t)) := by
    rw [hfact, mul_pow, ofReal_pow]; ring
  have hz := hr t
  rw [hid, mul_im, ofReal_im, ofReal_re, zero_mul, add_zero] at hz
  exact ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero n ht₀)).symm

/-- **Line directions supporting a nonconstant entire function with real values.**
Let $S\subseteq\mathbb C$ contain $1$. A nonconstant entire function that takes real values on
every line $u\mathbb R$ for $u\in S$ exists if and only if there is one positive integer $n$
such that $u^n$ is real for every $u\in S$.

Source: proved here. -/
theorem exists_nonconstant_entire_real_on_lines_iff (S : Set ℂ) (h₁ : 1 ∈ S) :
    (∃ f : ℂ → ℂ, (∀ z, AnalyticAt ℂ f z) ∧ (∃ z, f z ≠ f 0) ∧
      ∀ u ∈ S, ∀ t : ℝ, (f (u * t)).im = 0) ↔ ∃ n : ℕ, 0 < n ∧ ∀ u ∈ S, (u ^ n).im = 0 := by
  constructor
  · rintro ⟨f, hf, ⟨z, hz⟩, hreal⟩
    let h (z : ℂ) := f z - f 0
    have hh (w : ℂ) : AnalyticAt ℂ h w := (hf w).sub analyticAt_const
    have hnt : analyticOrderAt h 0 ≠ ⊤ := by
      intro ht
      have he := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 hh).mp ht
      exact hz (sub_eq_zero.mp (congrFun he z))
    let n := analyticOrderNatAt h 0
    have hn : 0 < n := ENat.toNat_pos (analyticOrderAt_ne_zero.mpr ⟨hh 0, sub_self _⟩) hnt
    obtain ⟨G, hG, hG₀, hfac⟩ := (hh 0).analyticOrderAt_ne_top.mp hnt
    have he : ∀ᶠ w in 𝓝 0, h w = w ^ n * G w := by
      filter_upwards [hfac] with w hw; simpa only [sub_zero, smul_eq_mul, n] using hw
    have hzero : (f 0).im = 0 := by simpa using hreal 1 h₁ 0
    have him (u : ℂ) (hu : u ∈ S) : (u ^ n * G 0).im = 0 :=
      leading_im_on_line hG.continuousAt he u (fun t => by simp [h, hreal u hu t, hzero])
    have hgi : (G 0).im = 0 := by simpa using him 1 h₁
    have hgr : (G 0).re ≠ 0 := fun ht => hG₀ (Complex.ext (by simpa using ht) (by simpa using hgi))
    refine ⟨n, hn, fun u hu => ?_⟩
    have hu₀ := him u hu
    rw [mul_im, hgi, mul_zero, zero_add] at hu₀
    exact (mul_eq_zero.mp hu₀).resolve_right hgr
  · rintro ⟨n, hn, hs⟩
    refine ⟨fun z => z ^ n, fun z => by fun_prop, ⟨1, by simp [zero_pow hn.ne']⟩, fun u hu t => ?_⟩
    change ((u * (t : ℂ)) ^ n).im = 0
    rw [mul_pow, ← ofReal_pow, mul_im, ofReal_im, hs u hu, mul_zero, zero_mul, add_zero]

private lemma rot_pow_im (θ : ℝ) (n : ℕ) :
    (exp ((θ : ℂ) * I) ^ n).im = Real.sin (n * θ) := by
  rw [← exp_nat_mul, ← mul_assoc, ← ofReal_natCast, ← ofReal_mul, exp_mul_I,
    ← ofReal_cos, ← ofReal_sin]
  rw [add_im, ofReal_im, zero_add, mul_I_im, ofReal_re]

/-- **Two lines at an irrational angle force constancy.** Fix $\theta\in\mathbb R$. A
nonconstant entire function can take real values on both $\mathbb R$ and $e^{i\theta}\mathbb R$
if and only if $\theta/\pi$ is rational.

Source: proved here. -/
theorem exists_nonconstant_entire_real_on_two_lines_iff (θ : ℝ) :
    (∃ f : ℂ → ℂ, (∀ z, AnalyticAt ℂ f z) ∧ (∃ z, f z ≠ f 0) ∧
      ∀ u ∈ ({1, exp ((θ : ℂ) * I)} : Set ℂ), ∀ t : ℝ, (f (u * t)).im = 0) ↔
      ¬ Irrational (θ / Real.pi) := by
  rw [exists_nonconstant_entire_real_on_lines_iff _ (by simp)]
  constructor
  · rintro ⟨n, hn, h⟩ hi
    have he := h (exp ((θ : ℂ) * I)) (by simp)
    rw [rot_pow_im, Real.sin_eq_zero_iff] at he
    obtain ⟨k, hk⟩ := he
    apply hi.ne_rational k (n : ℤ)
    push_cast; field_simp [Real.pi_ne_zero, Nat.cast_ne_zero.mpr hn.ne']; linarith
  · intro hrat
    obtain ⟨q, hq⟩ : ∃ q : ℚ, (q : ℝ) = θ / Real.pi := by
      simpa [Irrational] using hrat
    refine ⟨q.den, q.den_pos, fun u hu => ?_⟩
    rcases hu with rfl | he
    · simp
    · rw [mem_singleton_iff.mp he, rot_pow_im, Real.sin_eq_zero_iff]
      refine ⟨q.num, ?_⟩
      rw [Rat.cast_def] at hq
      field_simp [Real.pi_ne_zero, Nat.cast_ne_zero.mpr q.den_nz] at hq
      linarith

end Complex
