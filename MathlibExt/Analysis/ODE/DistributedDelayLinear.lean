/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.DelayEquilibriumStability
public import MathlibExt.Analysis.ODE.ImpulsiveLinear
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Linear equations with a distributed delay

A *delay kernel* on `[0, h]` (`IsDelayKernel`) is an integrable function `f ≥ 0` on `[0, h]` with
`∫₀ʰ f = 1`. This file studies the scalar linear equation with distributed delay

  `y'(t) = -a₁ y(t) + a₂ ∫₀ʰ f(s) y(t - s) ds`, `t > 0`,

whose solutions (`IsSolution`) are continuous paths `y : ℝ → ℝ`; their values for `t ≤ 0` are
the history. For `a₁ > 0`, `a₂ ≥ 0` and `h > 0`, the trivial solution is globally asymptotically
stable (Lyapunov stable, in the sense of
`MathlibExt.Dynamics.DelayEquilibriumStability.IsLyapunovStable`, and attracting every solution)
exactly when `a₂ < a₁` (`isGloballyAsymptoticallyStable_iff`, Beretta and Takeuchi).
For `0 ≤ a₂ < a₁` a solution never exceeds the largest absolute value of its history on
`[-h, 0]` (`abs_le_of_abs_le_history`), and the converse rests on `isSolution_exp`: `e^{λt}` is a
solution whenever `λ + a₁ = a₂ ∫₀ʰ f(s) e^{-λs} ds`.

The attractivity half holds for differential inequalities: a function bounded above with
`y' ≤ -a₁ y + a₂ ∫₀ʰ f(s) y(t - s) ds` eventually stays below every `ε > 0`
(`eventually_le_of_le_delay`). This comparison is used for threshold results of epidemic models
with a distributed incubation delay.

## Main definitions

* `IsDelayKernel`, `IsSolution`, `IsGloballyAsymptoticallyStable`.

## Main results

* `eventually_le_of_le_delay`: the comparison for differential inequalities with `0 ≤ a₂ < a₁`.
* `abs_le_of_abs_le_history`: solutions are bounded by their history when `0 ≤ a₂ < a₁`.
* `isSolution_exp`: `e^{λt}` is a solution when `λ + a₁ = a₂ ∫₀ʰ f(s) e^{-λs} ds`.
* `isGloballyAsymptoticallyStable_iff`: Lemma 2 of Gao, Teng, Nieto and Torres (2007), after
  Beretta and Takeuchi.

## References

* S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with pulse
  vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007 (2007),
  64870, Section 2, Lemma 2 (Eq. (20)) and Eq. (5), doi:10.1155/2007/64870.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory
open MathlibExt.Dynamics.DelayEquilibriumStability (IsLyapunovStable)

namespace MathlibExt.Analysis.ODE.DistributedDelayLinear

/-- **Delay kernel.** `f` is nonnegative on `[0, h]`, interval integrable on `[0, h]` and
`∫₀ʰ f(s) ds = 1`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 1, Eq. (5). -/
structure IsDelayKernel (h : ℝ) (f : ℝ → ℝ) : Prop where
  /-- Nonnegativity on `[0, h]`. -/
  nonneg : ∀ s ∈ Icc 0 h, 0 ≤ f s
  /-- Integrability on `[0, h]`. -/
  intervalIntegrable : IntervalIntegrable f volume 0 h
  /-- Unit mass. -/
  integral_eq_one : ∫ s in 0..h, f s = 1

/-- **Solution of the linear distributed-delay equation.** `y` is continuous on `ℝ` and
`y'(t) = -a₁ y(t) + a₂ ∫₀ʰ f(s) y(t - s) ds` for every `t > 0`; the values for `t ≤ 0` are the
history.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 2, Lemma 2, Eq. (20). -/
def IsSolution (a₁ a₂ h : ℝ) (f y : ℝ → ℝ) : Prop :=
  Continuous y ∧
    ∀ t, 0 < t → HasDerivAt y (-a₁ * y t + a₂ * ∫ s in 0..h, f s * y (t - s)) t

/-- **Global asymptotic stability of the trivial solution.** The zero solution is Lyapunov stable
(`IsLyapunovStable`, histories measured on `(-∞, 0]`) and every solution tends to `0`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 2, Lemma 2. -/
def IsGloballyAsymptoticallyStable (a₁ a₂ h : ℝ) (f : ℝ → ℝ) : Prop :=
  IsLyapunovStable (IsSolution a₁ a₂ h f) (0 : ℝ) ∧
    ∀ y, IsSolution a₁ a₂ h f y → Tendsto y atTop (𝓝 0)

variable {a₁ a₂ h : ℝ} {f : ℝ → ℝ}

private theorem integral_le_of_le (hf : IsDelayKernel h f) (hh : 0 ≤ h) {y : ℝ → ℝ} {K : ℝ}
    (hy : ContinuousOn y (uIcc 0 h)) (hle : ∀ s ∈ Icc 0 h, y s ≤ K) :
    ∫ s in 0..h, f s * y s ≤ K := by
  calc ∫ s in 0..h, f s * y s ≤ ∫ s in 0..h, f s * K :=
        intervalIntegral.integral_mono_on hh (hf.intervalIntegrable.mul_continuousOn hy)
          (hf.intervalIntegrable.mul_const K)
          (fun s hs => mul_le_mul_of_nonneg_left (hle s hs) (hf.nonneg s hs))
    _ = K := by rw [intervalIntegral.integral_mul_const, hf.integral_eq_one, one_mul]

private theorem continuousAt_of_lt {y : ℝ → ℝ} {t₀ x : ℝ} (hcont : ContinuousOn y (Ici (t₀ - h)))
    (hx : t₀ - h < x) : ContinuousAt y x :=
  hcont.continuousAt (Ici_mem_nhds hx)

private theorem eventually_le_step {y y' : ℝ → ℝ} {t₀ τ T K : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 ≤ a₂)
    (hh : 0 < h) (hτ : 0 < τ) (hf : IsDelayKernel h f) (hcont : ContinuousOn y (Ici (t₀ - h)))
    (hd : ∀ k : ℕ, ∀ t ∈ Ioo (k * τ) ((k + 1) * τ), t₀ < t → HasDerivAt y (y' t) t)
    (hle : ∀ k : ℕ, ∀ t ∈ Ioo (k * τ) ((k + 1) * τ), t₀ < t →
      y' t ≤ -a₁ * y t + a₂ * ∫ s in 0..h, f s * y (t - s))
    (hT : t₀ ≤ T) (hyK : ∀ t, T ≤ t → y t ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ T', T ≤ T' ∧ ∀ t, T' ≤ t → y t ≤ a₂ / a₁ * K + ε := by
  have hwin : ∀ t, T + h ≤ t → ∫ s in 0..h, f s * y (t - s) ≤ K := by
    intro t ht
    refine integral_le_of_le hf hh.le (y := fun s => y (t - s)) ?_ (fun s hs => hyK _ ?_)
    · refine hcont.comp (by fun_prop) (fun s hs => ?_)
      rw [uIcc_of_le hh.le] at hs
      simp only [mem_Ici]; linarith [hs.2]
    · linarith [hs.2]
  -- the first grid point after `T + h`
  set k₀ : ℕ := ⌈(T + h) / τ⌉₊
  have hk₀ : T + h ≤ k₀ * τ := by
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil ((T + h) / τ)) hτ.le
    rwa [div_mul_cancel₀ _ hτ.ne'] at this
  set c := a₂ * K / a₁
  have hcmp := MathlibExt.Analysis.ODE.ImpulsiveLinear.le_max_mul_exp_of_pulses
    (g := fun t => y t - c) (g' := y') (r := fun k => y (k * τ) - c) (b := a₁) hτ k₀
    (fun k hk t ht => (hd k t ht (by
      have : (k₀ : ℝ) * τ ≤ k * τ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hτ.le
      linarith [ht.1])).sub_const c)
    (fun k hk t ht => by
      have hkt : (k₀ : ℝ) * τ ≤ k * τ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hτ.le
      have h1 := hle k t ht (by linarith [ht.1])
      have h2 := mul_le_mul_of_nonneg_left (hwin t (by linarith [ht.1])) ha₂
      have h3 : -a₁ * (y t - c) = -a₁ * y t + a₂ * K := by
        simp only [c]; field_simp; ring
      rw [h3]; linarith)
    (fun k hk => (continuousAt_of_lt hcont (by
      have : (k₀ : ℝ) * τ ≤ k * τ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hτ.le
      nlinarith)).continuousWithinAt.sub continuousWithinAt_const)
    (fun k hk => ((continuousAt_of_lt hcont (by
      have : (k₀ : ℝ) * τ ≤ k * τ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hτ.le
      linarith)).tendsto.mono_left nhdsWithin_le_nhds).sub_const c)
    (fun k _ => le_max_left _ _)
  -- the decaying term is eventually below `ε`
  set C := max (y (k₀ * τ) - c) 0
  have hlim : Tendsto (fun t => C * exp (-a₁ * (t - k₀ * τ))) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => -a₁ * (t - k₀ * τ)) atTop atBot :=
      (tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop_of_neg (by linarith)
    simpa using (tendsto_exp_atBot.comp this).const_mul C
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max T₁ (k₀ * τ), by linarith [le_max_right T₁ (k₀ * τ)], fun t ht => ?_⟩
  have h1 := hcmp t (le_of_max_le_right ht)
  have h2 := hT₁ t (le_of_max_le_left ht)
  have h4 : c = a₂ / a₁ * K := by simp only [c]; ring
  linarith

/-- **Comparison for distributed-delay inequalities.** Let `y`, `y'` and `f` be real-valued
functions on `ℝ`, with real parameters `a₁`, `a₂`, `h`, `τ`, `t₀` and `B`. Assume `0 ≤ a₂ < a₁`,
`h > 0` and `τ > 0`, and that `f` is a delay kernel (nonnegative and interval integrable on
`[0, h]`, with integral one). Assume `y` is continuous on `[t₀ - h, ∞)` and `y(t) ≤ B` there.
For every `k : ℕ` (including zero) and every `t ∈ (kτ, (k + 1)τ)` with `t > t₀`, assume `y`
has derivative `y'(t)` at `t` and `y'(t) ≤ -a₁ y(t) + a₂ ∫₀ʰ f(s) y(t - s) ds`.
Then for every `ε > 0` there is a real `T` such that `y(t) ≤ ε` for all `t ≥ T`.

The general inequality comparison, including the case `a₂ = 0`, is derived here; it is not
Lemma 2 itself.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Appendix, proof of Theorem 1 (the comparison (A.4)–(A.5) with Lemma 2). -/
theorem eventually_le_of_le_delay {y y' : ℝ → ℝ} {t₀ τ B : ℝ} (ha₂ : 0 ≤ a₂)
    (ha : a₂ < a₁) (hh : 0 < h) (hτ : 0 < τ) (hf : IsDelayKernel h f)
    (hcont : ContinuousOn y (Ici (t₀ - h))) (hB : ∀ t, t₀ - h ≤ t → y t ≤ B)
    (hd : ∀ k : ℕ, ∀ t ∈ Ioo (k * τ) ((k + 1) * τ), t₀ < t → HasDerivAt y (y' t) t)
    (hle : ∀ k : ℕ, ∀ t ∈ Ioo (k * τ) ((k + 1) * τ), t₀ < t →
      y' t ≤ -a₁ * y t + a₂ * ∫ s in 0..h, f s * y (t - s)) :
    ∀ ε > 0, ∀ᶠ t in atTop, y t ≤ ε := by
  have ha₁ : 0 < a₁ := ha₂.trans_lt ha
  intro ε hε
  set r := a₂ / a₁ with hr
  have hr0 : 0 ≤ r := div_nonneg ha₂ ha₁.le
  have hr1 : r < 1 := (div_lt_one ha₁).mpr ha
  set η := ε * (1 - r) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; have : 0 < 1 - r := by linarith
                         positivity
  -- iterate the step `K ↦ r K + η`
  have hiter : ∀ n : ℕ, ∃ T, t₀ ≤ T ∧ ∀ t, T ≤ t →
      y t ≤ r ^ n * max B 0 + η * ∑ i ∈ Finset.range n, r ^ i := by
    intro n
    induction n with
    | zero =>
      refine ⟨t₀, le_rfl, fun t ht => ?_⟩
      simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      exact (hB t (by linarith)).trans (le_max_left B 0)
    | succ n ih =>
      obtain ⟨T, hT, hyT⟩ := ih
      obtain ⟨T', hTT', hyT'⟩ := eventually_le_step ha₁ ha₂ hh hτ hf hcont hd hle hT hyT hη0
      refine ⟨T', hT.trans hTT', fun t ht => (hyT' t ht).trans (le_of_eq ?_)⟩
      rw [← hr, geom_sum_succ, pow_succ]
      ring
  -- the geometric part
  have hgeom : ∀ n : ℕ, η * ∑ i ∈ Finset.range n, r ^ i ≤ ε / 2 := by
    intro n
    have hs : ∑ i ∈ Finset.range n, r ^ i ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr1.ne, show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
        rw [← neg_sub (r ^ n), ← neg_sub r, neg_div_neg_eq]]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 n]) (by linarith)
    calc η * ∑ i ∈ Finset.range n, r ^ i ≤ η * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hs hη0.le
      _ = ε / 2 := by rw [hη]; field_simp [show (1 - r) ≠ 0 by linarith]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, r ^ n * max B 0 ≤ ε / 2 := by
    have hlim : Tendsto (fun n : ℕ => r ^ n * max B 0) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (max B 0)
    exact (hlim.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < ε / 2))).exists
  obtain ⟨T, -, hyT⟩ := hiter n
  filter_upwards [eventually_ge_atTop T] with t ht
  have := hyT t ht
  linarith [hgeom n]

private theorem neg_isSolution {y : ℝ → ℝ} (hy : IsSolution a₁ a₂ h f y) :
    IsSolution a₁ a₂ h f (fun t => -y t) := by
  refine ⟨hy.1.neg, fun t ht => (hy.2 t ht).neg.congr_deriv ?_⟩
  simp only [mul_neg, intervalIntegral.integral_neg]
  ring

-- A solution stays below every level above the largest absolute value of its history.
private theorem lt_of_abs_le_history (ha₂ : 0 ≤ a₂) (ha : a₂ < a₁) (hh : 0 < h)
    (hf : IsDelayKernel h f) {y : ℝ → ℝ} (hy : IsSolution a₁ a₂ h f y) {M : ℝ}
    (hM : ∀ s ∈ Icc (-h) 0, |y s| ≤ M) {η : ℝ} (hη : 0 < η) : ∀ t, 0 ≤ t → y t < M + η := by
  by_contra hcon
  push Not at hcon
  set A := {t | 0 ≤ t ∧ M + η ≤ y t} with hA
  have hAne : A.Nonempty := by obtain ⟨t, ht, hyt⟩ := hcon; exact ⟨t, ht, hyt⟩
  have hAbdd : BddBelow A := ⟨0, fun t ht => ht.1⟩
  have hAcl : IsClosed A := by
    have := (hy.1.continuousOn (s := Ici 0)).preimage_isClosed_of_isClosed isClosed_Ici
      (isClosed_Ici (a := M + η))
    convert this using 1
    ext t; exact Iff.rfl
  set t₁ := sInf A
  have ht₁ : t₁ ∈ A := hAcl.csInf_mem hAne hAbdd
  have hbefore : ∀ t, 0 ≤ t → t < t₁ → y t < M + η := by
    intro t ht htt
    by_contra hc
    push Not at hc
    exact notMem_of_lt_csInf htt hAbdd ⟨ht, hc⟩
  have hM0 : |y 0| ≤ M := hM 0 ⟨by linarith, le_rfl⟩
  have ht₁pos : 0 < t₁ := by
    rcases eq_or_lt_of_le ht₁.1 with h0 | h0
    · have := ht₁.2; rw [← h0] at this; linarith [le_abs_self (y 0)]
    · exact h0
  -- `y t₁ = M + η`
  have hyt₁ : y t₁ = M + η := by
    refine le_antisymm ?_ ht₁.2
    have hcont := (hy.1.tendsto t₁).mono_left (nhdsWithin_le_nhds (s := Iio t₁))
    refine le_of_tendsto hcont ?_
    filter_upwards [Ioo_mem_nhdsLT ht₁pos] with t ht
    exact (hbefore t ht.1.le ht.2).le
  -- the window lies below `M + η`
  have hwin : ∫ s in 0..h, f s * y (t₁ - s) ≤ M + η := by
    refine integral_le_of_le hf hh.le (y := fun s => y (t₁ - s))
      (hy.1.comp (continuous_const.sub continuous_id)).continuousOn fun s hs => ?_
    rcases lt_or_ge (t₁ - s) 0 with hneg | hnn
    · have := hM (t₁ - s) ⟨by linarith [hs.2], hneg.le⟩
      linarith [le_abs_self (y (t₁ - s))]
    · rcases eq_or_lt_of_le hs.1 with h0 | h0
      · rw [← h0, sub_zero, hyt₁]
      · exact (hbefore _ hnn (by linarith)).le
  -- the derivative at `t₁` is negative, but `y` reaches `M + η` from below
  have hd := hy.2 t₁ ht₁pos
  have hneg : -a₁ * y t₁ + a₂ * ∫ s in 0..h, f s * y (t₁ - s) < 0 := by
    have h1 := mul_le_mul_of_nonneg_left hwin ha₂
    have hMη : 0 < M + η := by linarith [abs_nonneg (y 0)]
    rw [hyt₁]
    nlinarith
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp (hd.hasDerivWithinAt (s := Iio t₁)))
  rw [sdiff_singleton_eq_self (lt_irrefl t₁)] at hslope
  have hge : 0 ≤ -a₁ * y t₁ + a₂ * ∫ s in 0..h, f s * y (t₁ - s) := by
    refine ge_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsLT ht₁pos] with t ht
    rw [slope_def_field]
    have h1 : y t - y t₁ < 0 := by rw [hyt₁]; linarith [hbefore t ht.1.le ht.2]
    have h2 : t - t₁ < 0 := by linarith [ht.2]
    exact (div_pos_of_neg_of_neg h1 h2).le
  linarith

/-- **Boundedness by the history.** For `h > 0` and a delay kernel `f` on `[0, h]`, if `0 ≤ a₂ < a₁`
and `|y(s)| ≤ M` on `[-h, 0]`, every solution satisfies `|y(t)| ≤ M` for `t ≥ 0`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 2, Lemma 2 (the stability part). -/
theorem abs_le_of_abs_le_history (ha₂ : 0 ≤ a₂) (ha : a₂ < a₁) (hh : 0 < h)
    (hf : IsDelayKernel h f) {y : ℝ → ℝ} (hy : IsSolution a₁ a₂ h f y) {M : ℝ}
    (hM : ∀ s ∈ Icc (-h) 0, |y s| ≤ M) {t : ℝ} (ht : 0 ≤ t) : |y t| ≤ M := by
  have hM' : ∀ s ∈ Icc (-h) 0, |(fun t => -y t) s| ≤ M := fun s hs => by
    simpa only [abs_neg] using hM s hs
  rw [abs_le]
  constructor
  · refine le_of_forall_pos_lt_add fun η hη => ?_
    have := lt_of_abs_le_history ha₂ ha hh hf (neg_isSolution hy) hM' hη t ht
    linarith
  · exact le_of_forall_pos_lt_add fun η hη =>
      lt_of_abs_le_history ha₂ ha hh hf hy hM hη t ht

/-- **Exponential solutions.** If `λ + a₁ = a₂ ∫₀ʰ f(s) e^{-λs} ds`, then `t ↦ e^{λt}` is a
solution.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 2, Lemma 2 (the characteristic equation of Eq. (20)). -/
theorem isSolution_exp {l : ℝ} (hl : l + a₁ = a₂ * ∫ s in 0..h, f s * exp (-l * s)) :
    IsSolution a₁ a₂ h f (fun t => exp (l * t)) := by
  refine ⟨by fun_prop, fun t _ => ?_⟩
  have hint : ∫ s in 0..h, f s * exp (l * (t - s)) =
      exp (l * t) * ∫ s in 0..h, f s * exp (-l * s) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext s
    rw [show l * (t - s) = l * t + -l * s by ring, exp_add]; ring
  have hd := ((hasDerivAt_id t).const_mul l).exp
  refine hd.congr_deriv ?_
  rw [hint, show a₂ * (exp (l * t) * ∫ s in 0..h, f s * exp (-l * s)) =
    exp (l * t) * (a₂ * ∫ s in 0..h, f s * exp (-l * s)) by ring, ← hl]
  simp only [id]; ring

private theorem continuousOn_charIntegral (hf : IsDelayKernel h f) (hh : 0 ≤ h) :
    ContinuousOn (fun l => ∫ s in 0..h, f s * exp (-l * s)) (Ici 0) := by
  intro l₀ hl₀
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun s => |f s|) ?_ ?_
    hf.intervalIntegrable.abs ?_
  · refine Eventually.of_forall fun l => ?_
    exact (hf.intervalIntegrable.mul_continuousOn (by fun_prop :
      ContinuousOn (fun s => exp (-l * s)) (uIcc 0 h))).def'.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with l hl
    refine Eventually.of_forall fun s hs => ?_
    rw [uIoc_of_le hh] at hs
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_exp]
    have : exp (-l * s) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp hl, hs.1])
    nlinarith [abs_nonneg (f s)]
  · exact Eventually.of_forall fun s _ => by fun_prop

/-- **Lemma 2 (Beretta and Takeuchi).** For `a₁ > 0`, `a₂ ≥ 0`, `h > 0` and a delay kernel `f`
on `[0, h]`, the trivial solution of `y' = -a₁ y + a₂ ∫₀ʰ f(s) y(t - s) ds` is globally
asymptotically stable if and only if `a₂ < a₁`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 2, Lemma 2. -/
theorem isGloballyAsymptoticallyStable_iff (ha₁ : 0 < a₁) (ha₂ : 0 ≤ a₂) (hh : 0 < h)
    (hf : IsDelayKernel h f) : IsGloballyAsymptoticallyStable a₁ a₂ h f ↔ a₂ < a₁ := by
  constructor
  · intro hgas
    by_contra hlt
    push Not at hlt
    -- a nonnegative real root `l` of the characteristic equation
    set φ : ℝ → ℝ := fun l => a₂ * (∫ s in 0..h, f s * exp (-l * s)) - a₁ - l
    have hc := (continuousOn_charIntegral hf hh.le).mono
      (Icc_subset_Ici_self : Icc (0 : ℝ) a₂ ⊆ Ici 0)
    have hφc : ContinuousOn φ (Icc 0 a₂) := by
      change ContinuousOn (fun l => a₂ * (∫ s in 0..h, f s * exp (-l * s)) - a₁ - l) (Icc 0 a₂)
      exact ((continuousOn_const.mul hc).sub continuousOn_const).sub continuousOn_id
    have hφ0 : 0 ≤ φ 0 := by
      have h1 : ∫ s in 0..h, f s * exp (-(0 : ℝ) * s) = 1 := by
        rw [← hf.integral_eq_one]; congr 1; ext s; simp
      change 0 ≤ a₂ * (∫ s in 0..h, f s * exp (-(0 : ℝ) * s)) - a₁ - 0
      rw [h1]; linarith
    have hφa : φ a₂ ≤ 0 := by
      have : ∫ s in 0..h, f s * exp (-a₂ * s) ≤ 1 :=
        integral_le_of_le hf hh.le (y := fun s => exp (-a₂ * s)) (by fun_prop)
          fun s hs => exp_le_one_iff.mpr (by nlinarith [hs.1])
      have := mul_le_mul_of_nonneg_left this ha₂
      change a₂ * (∫ s in 0..h, f s * exp (-a₂ * s)) - a₁ - a₂ ≤ 0
      linarith
    obtain ⟨l, hl, hφl⟩ := intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ a₂) hφc
      ⟨hφa, hφ0⟩
    have hsol := isSolution_exp (a₁ := a₁) (a₂ := a₂) (h := h) (f := f) (l := l)
      (eq_of_sub_eq_zero (by
        rw [show l + a₁ - a₂ * (∫ s in 0..h, f s * exp (-l * s)) = -φ l by simp only [φ]; ring,
          hφl, neg_zero]))
    have hlim := hgas.2 _ hsol
    have hge : ∀ t, 0 ≤ t → 1 ≤ exp (l * t) := fun t ht =>
      one_le_exp (mul_nonneg hl.1 ht)
    have : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim (by
      filter_upwards [eventually_ge_atTop 0] with t ht using hge t ht)
    linarith
  · intro ha
    refine ⟨fun ε hε => ⟨ε, hε, fun y hy hhist t ht => ?_⟩, fun y hy => ?_⟩
    · -- the largest absolute value of the history on `[-h, 0]` is below `ε`
      obtain ⟨s₀, hs₀, hmax⟩ := (isCompact_Icc (a := -h) (b := 0)).exists_isMaxOn
        ⟨0, by linarith, le_rfl⟩ (hy.1.abs.continuousOn)
      have h1 := abs_le_of_abs_le_history ha₂ ha hh hf hy (M := |y s₀|)
        (fun s hs => hmax hs) ht
      have h2 := hhist s₀ hs₀.2
      simp only [Real.dist_eq, sub_zero] at h2 ⊢
      linarith
    · obtain ⟨s₀, hs₀, hmax⟩ := (isCompact_Icc (a := -h) (b := 0)).exists_isMaxOn
        ⟨0, by linarith, le_rfl⟩ (hy.1.abs.continuousOn)
      have hb : ∀ t, -h ≤ t → |y t| ≤ |y s₀| := by
        intro t ht
        rcases le_total t 0 with ht0 | ht0
        · exact hmax ⟨ht, ht0⟩
        · exact abs_le_of_abs_le_history ha₂ ha hh hf hy (fun s hs => hmax hs) ht0
      have hup := eventually_le_of_le_delay (t₀ := 0) (B := |y s₀|) ha₂ ha hh one_pos hf
        hy.1.continuousOn (fun t ht => (le_abs_self _).trans (hb t (by simpa using ht)))
        (fun k t _ ht => hy.2 t ht) (fun k t _ _ => le_rfl)
      have hlo := eventually_le_of_le_delay (y := fun t => -y t) (t₀ := 0) (B := |y s₀|)
        ha₂ ha hh one_pos hf (neg_isSolution hy).1.continuousOn
        (fun t ht => (neg_le_abs _).trans (hb t (by simpa using ht)))
        (fun k t _ ht => (neg_isSolution hy).2 t ht) (fun k t _ _ => le_rfl)
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hup (ε / 2) (by linarith))
      obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hlo (ε / 2) (by linarith))
      refine ⟨max T₁ T₂, fun t ht => ?_⟩
      have h1 := hT₁ t (le_of_max_le_left ht)
      have h2 := hT₂ t (le_of_max_le_right ht)
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith

end MathlibExt.Analysis.ODE.DistributedDelayLinear
