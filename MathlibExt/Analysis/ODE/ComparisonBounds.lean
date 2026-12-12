/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic

/-!
# Scalar comparison bounds and a nonvanishing criterion

Comparison estimates on `[0, t]` for real functions with two-sided derivatives, shared by the
uniform quasi-steady-state bounds for irreversible and reversible Michaelis–Menten kinetics,
and a scalar nonvanishing criterion from a divergent reciprocal integral.

## Main results

* `le_of_lt_on_eq`: if `f(0) ≤ B(0)` and `f' < B'` wherever `f = B` on `[0, T)`, then
  `f ≤ B` on `[0, T]` (Mathlib's `image_le_of_deriv_right_lt_deriv_boundary'` with
  two-sided derivatives).
* `le_of_decay`, `abs_le_of_decay`: if `w' = -a w + g` with `a ≥ λ > 0` and `g ≤ G`
  (resp. `|g| ≤ G`), then `w(t) ≤ |w(0)| e^{-λ t} + G/λ` (resp. `|w(t)| ≤ …`).
* `le_of_decay_from`: the same one-sided estimate from a time `T`,
  `w(t) ≤ |w(T)| e^{-λ (t - T)} + G/λ` for `t ≥ T`.
* `tendsto_zero_of_decay`: if `w' = -a w` with `a ≥ λ > 0` for `t ≥ T`, then `w(t) → 0` as
  `t → ∞`.
* `le_of_drift`, `abs_le_of_drift`: if `d' ≤ h` wherever `d ≥ 0` (and `-d' ≤ h` wherever
  `d ≤ 0` for the two-sided form), with `H' = h`, `H(0) = 0` and `H ≥ 0`, then
  `d(t) ≤ |d(0)| + H(t)` (resp. `|d(t)| ≤ …`).
* `ne_zero_of_lintegral_one_div_eq_top`: if `a` is positive and continuous on `(0, ∞)` and
  `1/a` has divergent integral at zero, and, for `s < T`, `y` is continuous on `[s, T]` and
  positive on `[s, T)`, with derivative `a (y r) * g` for some `g ≥ -K` at every `r ∈ (s, T)`,
  then `y T ≠ 0`.

## References

* Michael A. Cohen and Stephen Grossberg, *Absolute stability of global pattern formation and
  parallel memory storage by competitive neural networks*, IEEE Transactions on Systems, Man,
  and Cybernetics SMC-13(5) (1983), 815–826, Lemma 1, p. 819, Eqs. (35)–(38).
  https://sites.bu.edu/steveg/files/2016/06/CohGro1983IEEE.pdf
-/

@[expose] public section

open Real Set

namespace MathlibExt.Analysis.ODE.ComparisonBounds

/-- Strict-boundary comparison on `[0, T]` for functions with two-sided derivatives. -/
theorem le_of_lt_on_eq {f f' B B' : ℝ → ℝ} {T : ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t) (hB : ∀ t ∈ Icc 0 T, HasDerivAt B (B' t) t)
    (h0 : f 0 ≤ B 0) (hbd : ∀ t ∈ Ico 0 T, f t = B t → f' t < B' t) :
    ∀ t ∈ Icc 0 T, f t ≤ B t :=
  image_le_of_deriv_right_lt_deriv_boundary'
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt) h0
    (fun t ht ↦ (hB t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hB t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hbd

/-- One-sided decay estimate: if `w' = -a w + g`, `a ≥ λ > 0` and `g ≤ G` on `t ≥ 0`, with
`G ≥ 0`, then `w(t) ≤ |w(0)| e^{-λ t} + G/λ` for every `t ≥ 0`. -/
theorem le_of_decay {w a g : ℝ → ℝ} {lam G : ℝ} (hlam : 0 < lam) (hG : 0 ≤ G)
    (hw : ∀ t, 0 ≤ t → HasDerivAt w (-a t * w t + g t) t)
    (ha : ∀ t, 0 ≤ t → lam ≤ a t) (hg : ∀ t, 0 ≤ t → g t ≤ G) {t : ℝ} (ht : 0 ≤ t) :
    w t ≤ |w 0| * exp (-lam * t) + G / lam := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  refine le_of_lt_on_eq (T := t) (f := w) (f' := fun r ↦ -a r * w r + g r)
    (B := fun r ↦ |w 0| * exp (-lam * r) + G / lam + δ)
    (B' := fun r ↦ |w 0| * (exp (-lam * r) * (-lam * 1)))
    (fun r hr ↦ hw r hr.1)
    (fun r _ ↦ (((((hasDerivAt_id' r).const_mul (-lam)).exp).const_mul |w 0|).add_const
      (G / lam)).add_const δ)
    (by simp only [mul_zero, exp_zero, mul_one]
        linarith [le_abs_self (w 0), div_nonneg hG hlam.le]) ?_ t ⟨ht, le_rfl⟩
  intro r hr heq
  have hwpos : 0 ≤ w r := by rw [heq]; positivity
  have h1 : -a r * w r ≤ -lam * w r := by nlinarith [ha r hr.1]
  have h2 := hg r hr.1
  have h3 : |w 0| * (exp (-lam * r) * (-lam * 1)) = -lam * w r + G + lam * δ := by
    rw [heq]; field_simp; ring
  rw [h3]
  nlinarith [mul_pos hlam hδ]

/-- Two-sided decay estimate: if `w' = -a w + g`, `a ≥ λ > 0` and `|g| ≤ G` on `t ≥ 0`, then
`|w(t)| ≤ |w(0)| e^{-λ t} + G/λ` for every `t ≥ 0`. -/
theorem abs_le_of_decay {w a g : ℝ → ℝ} {lam G : ℝ} (hlam : 0 < lam)
    (hw : ∀ t, 0 ≤ t → HasDerivAt w (-a t * w t + g t) t)
    (ha : ∀ t, 0 ≤ t → lam ≤ a t) (hg : ∀ t, 0 ≤ t → |g t| ≤ G) {t : ℝ} (ht : 0 ≤ t) :
    |w t| ≤ |w 0| * exp (-lam * t) + G / lam := by
  have hG : 0 ≤ G := (abs_nonneg _).trans (hg 0 le_rfl)
  rw [abs_le]
  constructor
  · have := le_of_decay (w := fun r ↦ -w r) (a := a) (g := fun r ↦ -g r) hlam hG
      (fun r hr ↦ (hw r hr).neg.congr_deriv (by ring)) ha
      (fun r hr ↦ (neg_le_abs _).trans (hg r hr)) ht
    simp only [abs_neg] at this
    linarith
  · exact le_of_decay hlam hG hw ha (fun r hr ↦ (le_abs_self _).trans (hg r hr)) ht

/-- **Decay estimate from a later time.** If `w' = -a w + g` for `t ≥ T`, with two-sided
derivatives, `a ≥ λ > 0` and `g ≤ G` there, and `G ≥ 0`, then
`w(t) ≤ |w(T)| e^{-λ (t - T)} + G/λ` for every `t ≥ T`.

Source: derived here. -/
theorem le_of_decay_from {w a g : ℝ → ℝ} {lam G T : ℝ} (hlam : 0 < lam) (hG : 0 ≤ G)
    (hw : ∀ t, T ≤ t → HasDerivAt w (-a t * w t + g t) t) (ha : ∀ t, T ≤ t → lam ≤ a t)
    (hg : ∀ t, T ≤ t → g t ≤ G) {t : ℝ} (ht : T ≤ t) :
    w t ≤ |w T| * exp (-lam * (t - T)) + G / lam := by
  have h := le_of_decay (w := fun s => w (T + s)) (a := fun s => a (T + s))
    (g := fun s => g (T + s)) hlam hG
    (fun s hs => by simpa using (hw (T + s) (by linarith)).comp_const_add T s)
    (fun s hs => ha _ (by linarith)) (fun s hs => hg _ (by linarith)) (sub_nonneg.2 ht)
  simpa using h

/-- **Exponential decay to zero.** If `w' = -a w` for `t ≥ T`, with two-sided derivatives and
`a ≥ λ > 0` there, then `w(t) → 0` as `t → ∞`.

Source: derived here. -/
theorem tendsto_zero_of_decay {w a : ℝ → ℝ} {lam T : ℝ} (hlam : 0 < lam)
    (hw : ∀ t, T ≤ t → HasDerivAt w (-a t * w t) t) (ha : ∀ t, T ≤ t → lam ≤ a t) :
    Filter.Tendsto w Filter.atTop (nhds 0) := by
  have hb : ∀ t, T ≤ t → |w t| ≤ |w T| * exp (-lam * (t - T)) := by
    intro t ht
    have h := abs_le_of_decay (w := fun s => w (T + s)) (a := fun s => a (T + s))
      (g := fun _ => 0) (G := 0) hlam
      (fun s hs => by simpa using (hw (T + s) (by linarith)).comp_const_add T s)
      (fun s hs => ha _ (by linarith)) (fun s _ => by simp) (sub_nonneg.2 ht)
    simpa using h
  have h1 : Filter.Tendsto (fun t : ℝ => lam * (t - T)) Filter.atTop Filter.atTop :=
    (Filter.tendsto_atTop_add_const_right Filter.atTop (-T) Filter.tendsto_id).const_mul_atTop
      hlam |>.congr fun t => by simp [sub_eq_add_neg]
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul |w T|
  have h3 : Filter.Tendsto (fun t => |w T| * exp (-lam * (t - T))) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, neg_mul] using h2
  exact squeeze_zero_norm' (Filter.eventually_atTop.2 ⟨T, fun t ht => by
    rw [Real.norm_eq_abs]; exact hb t ht⟩) h3

/-- One-sided drift estimate: if, on `t ≥ 0`, `d' ≤ h` wherever `d ≥ 0`, `H' = h` and `H ≥ 0`,
with `H(0) = 0`, then `d(t) ≤ |d(0)| + H(t)` for every `t ≥ 0`. -/
theorem le_of_drift {d d' H h : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt d (d' t) t) (hH : ∀ t, 0 ≤ t → HasDerivAt H (h t) t)
    (hH0 : H 0 = 0) (hHnn : ∀ t, 0 ≤ t → 0 ≤ H t)
    (hbd : ∀ t, 0 ≤ t → 0 ≤ d t → d' t ≤ h t) {t : ℝ} (ht : 0 ≤ t) :
    d t ≤ |d 0| + H t := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ := ε / (t + 1) with hδdef
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hδt : δ * t ≤ ε := by
    rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  have key := le_of_lt_on_eq (T := t) (f := d) (f' := d')
    (B := fun r ↦ |d 0| + H r + δ * r) (B' := fun r ↦ h r + δ * 1)
    (fun r hr ↦ hd r hr.1)
    (fun r hr ↦ ((hH r hr.1).const_add |d 0|).add ((hasDerivAt_id' r).const_mul δ))
    (by simp only [hH0, mul_zero, add_zero]; exact le_abs_self _) ?_ t ⟨ht, le_rfl⟩
  · linarith
  · intro r hr heq
    have : 0 ≤ d r := by
      rw [heq]; have := hHnn r hr.1; have := abs_nonneg (d 0); nlinarith [hr.1]
    linarith [hbd r hr.1 this]

/-- Two-sided drift estimate. -/
theorem abs_le_of_drift {d d' H h : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt d (d' t) t) (hH : ∀ t, 0 ≤ t → HasDerivAt H (h t) t)
    (hH0 : H 0 = 0) (hHnn : ∀ t, 0 ≤ t → 0 ≤ H t)
    (hbd : ∀ t, 0 ≤ t → 0 ≤ d t → d' t ≤ h t)
    (hbd' : ∀ t, 0 ≤ t → d t ≤ 0 → -d' t ≤ h t) {t : ℝ} (ht : 0 ≤ t) :
    |d t| ≤ |d 0| + H t := by
  rw [abs_le]
  constructor
  · have := le_of_drift (d := fun r ↦ -d r) (d' := fun r ↦ -d' r) (fun r hr ↦ (hd r hr).neg)
      hH hH0 hHnn (fun r hr hr' ↦ hbd' r hr (by simpa using hr')) ht
    simp only [abs_neg] at this
    linarith
  · exact le_of_drift hd hH hH0 hHnn hbd ht

open MeasureTheory in
/-- **Nonvanishing from a divergent reciprocal integral.** Suppose `a` is continuous and
positive on `(0, ∞)` and the integral of `1 / a` over `(0, ε]` is infinite for some `ε > 0`.
Let `s < T`. If `y` is continuous on `[s, T]`, positive on `[s, T)`, and on `(s, T)` its
derivative is `a (y r)` times a factor bounded below by `-K`, then `y T ≠ 0`. -/
theorem ne_zero_of_lintegral_one_div_eq_top {a y : ℝ → ℝ} {s T ε K : ℝ}
    (ha : ContinuousOn a (Ioi 0)) (ha_pos : ∀ r > 0, 0 < a r)
    (hsT : s < T)
    (hy : ContinuousOn y (Icc s T))
    (hy_pos : ∀ r ∈ Ico s T, 0 < y r)
    (hderiv : ∀ r ∈ Ioo s T, ∃ g : ℝ, -K ≤ g ∧ HasDerivAt y (a (y r) * g) r)
    (hinf : ∫⁻ z in Ioc 0 ε, ENNReal.ofReal (1 / a z) = ⊤) : y T ≠ 0 := by
  have hε : 0 < ε := by
    by_contra! h
    have hempty : Ioc (0 : ℝ) ε = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hz =>
      (not_lt_of_ge (hz.2.trans h)) hz.1
    simp [hempty] at hinf
  intro hyT
  let B := max K 0
  have hB : 0 ≤ B := le_max_right _ _
  -- Integrate only away from zero. The finite rate bound controls all positive cutoffs.
  let f : ℝ → ℝ := fun z => 1 / a z
  let H : ℝ → ℝ := fun u => ∫ z in u..ε, f z
  have hf : ContinuousOn f (Ioi 0) := continuousOn_const.div ha fun z hz => (ha_pos z hz).ne'
  have hsub (l : ℝ) (hl : 0 < l) : uIcc l ε ⊆ Ioi (0 : ℝ) := fun _ hz =>
    (lt_min hl hε).trans_le hz.1
  have hH (l : ℝ) (hl : 0 < l) : HasDerivAt H (-f l) l :=
    intervalIntegral.integral_hasDerivAt_left (hf.mono (hsub l hl)).intervalIntegrable
      (hf.stronglyMeasurableAtFilter isOpen_Ioi _ hl)
      (hf.continuousAt (isOpen_Ioi.mem_nhds hl))
  have hbound (r : ℝ) (hr : r ∈ Ico s T) : H (y r) ≤ H (y s) + B * (T - s) := by
    have hcont : ContinuousOn (fun z => H (y z) - B * z) (Icc s r) := by
      have hHy : ContinuousOn (fun z => H (y z)) (Icc s r) := by
        intro z hz
        have hzy := (hy z ⟨hz.1, hz.2.trans hr.2.le⟩).mono (Icc_subset_Icc_right hr.2.le)
        exact (hH _ (hy_pos z ⟨hz.1, hz.2.trans_lt hr.2⟩)).continuousAt.comp_continuousWithinAt hzy
      exact hHy.sub (continuous_const.mul continuous_id).continuousOn
    have hcomp (z : ℝ) (hz : z ∈ Ioo s r) :
        ∃ g ≥ -B, HasDerivAt (fun u => H (y u) - B * u) (-g - B) z := by
      have hp := hy_pos z ⟨hz.1.le, hz.2.trans hr.2⟩
      obtain ⟨g, hge, hg⟩ := hderiv z ⟨hz.1, hz.2.trans hr.2⟩
      refine ⟨g, (neg_le_neg (le_max_left K 0)).trans hge, ?_⟩
      have hd : HasDerivAt (fun u => H (y u) - B * u)
          (-f (y z) * (a (y z) * g) - B * 1) z :=
        ((hH _ hp).comp z hg).fun_sub ((hasDerivAt_id' z).const_mul B)
      dsimp only [f] at hd
      rwa [mul_one, neg_mul, one_div, ← mul_assoc, inv_mul_cancel₀ (ha_pos _ hp).ne', one_mul] at hd
    have hanti : AntitoneOn (fun z => H (y z) - B * z) (Icc s r) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc s r) hcont ?_ ?_
      · intro z hz
        rw [interior_Icc] at hz
        obtain ⟨_, _, hg⟩ := hcomp z hz
        exact hg.differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        obtain ⟨g, hge, hg⟩ := hcomp z hz
        rw [hg.deriv]
        linarith
    have hs := hanti (left_mem_Icc.mpr hr.1) (right_mem_Icc.mpr hr.1) hr.1
    dsimp at hs
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2.le s) hB]
  have hcut (l : ℝ) (hl : 0 < l) (hle : l ≤ ε) :
      (∫⁻ z in Ioc l ε, ENNReal.ofReal (f z)) ≤ ENNReal.ofReal (H (y s) + B * (T - s)) := by
    have hspos := hy_pos s ⟨le_rfl, hsT⟩
    let q := min l (y s / 2)
    have hq : 0 < q := lt_min hl (by positivity)
    have hq' : q < y s := (min_le_right _ _).trans_lt (by linarith)
    obtain ⟨r, hr, hval⟩ := intermediate_value_Ioo' hsT.le hy
      (show q ∈ Ioo (y T) (y s) from ⟨hyT.symm ▸ hq, hq'⟩)
    have hqr : q ≤ ε := (min_le_left _ _).trans hle
    have hmono : (∫⁻ z in Ioc l ε, ENNReal.ofReal (f z)) ≤
        (∫⁻ z in Ioc q ε, ENNReal.ofReal (f z)) :=
      lintegral_mono_set (Ioc_subset_Ioc_left (min_le_left l (y s / 2)))
    refine hmono.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal, ← intervalIntegral.integral_of_le hqr]
    · exact ENNReal.ofReal_le_ofReal (by simpa only [hval] using hbound r ⟨hr.1.le, hr.2⟩)
    · exact ((hf.mono (hsub q hq)).intervalIntegrable (μ := volume)).1.integrable
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun z hz =>
        div_nonneg zero_le_one (ha_pos z (hq.trans hz.1)).le
  let cut (n : ℕ) : ℝ := ε / (n + 1)
  have hc_pos (n : ℕ) : 0 < cut n := by dsimp [cut]; positivity
  have hc_le (n : ℕ) : cut n ≤ ε := by
    exact div_le_self hε.le (by simp)
  have hanti : Antitone cut := by
    intro m n hmn
    exact div_le_div_of_nonneg_left hε.le (by positivity) (by gcongr)
  have hU : (⋃ n, Ioc (cut n) ε) = Ioc 0 ε := by
    ext z
    simp only [mem_iUnion, mem_Ioc]
    constructor
    · rintro ⟨n, hn, hle⟩
      exact ⟨(hc_pos n).trans hn, hle⟩
    · rintro ⟨hz, hle⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < z / ε by positivity)
      refine ⟨n, ?_, hle⟩
      calc
        cut n = (1 / ((n : ℝ) + 1)) * ε := by simp [cut, div_eq_inv_mul, mul_comm]
        _ < z / ε * ε := mul_lt_mul_of_pos_right hn hε
        _ = z := div_mul_cancel₀ z hε.ne'
  change (∫⁻ z in Ioc 0 ε, ENNReal.ofReal (f z)) = ⊤ at hinf
  rw [← hU, setLIntegral_iUnion_of_directed (fun z => ENNReal.ofReal (f z))] at hinf
  · have hfin : (⨆ n, ∫⁻ z in Ioc (cut n) ε, ENNReal.ofReal (f z)) ≤
        ENNReal.ofReal (H (y s) + B * (T - s)) := iSup_le fun n => hcut _ (hc_pos n) (hc_le n)
    rw [hinf, top_le_iff] at hfin
    exact ENNReal.ofReal_ne_top hfin
  · exact (show Monotone (fun n => Ioc (cut n) ε) from
      fun _ _ h => Ioc_subset_Ioc_left (hanti h)).directed_le

end MathlibExt.Analysis.ODE.ComparisonBounds
