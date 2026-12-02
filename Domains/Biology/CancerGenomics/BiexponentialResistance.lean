/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Biexponential model of sensitive and pre-existing resistant cells

At the start of a constant-effect treatment (`t = 0`) a tumour holds sensitive cells of total size
`a > 0`, which decline exponentially at net rate `b < 0`, and pre-existing resistant cells of
total size `c ≥ 0`, which grow exponentially at net rate `d > 0`, independently of the sensitive
cells. Its total size is `V(t) = a e^{bt} + c e^{dt}` for `t ≥ 0`. Under these hypotheses `V` is
strictly convex on `[0, ∞)`. When `0 < c d < a |b|` it decreases to a unique minimum at
`t* = log (a |b| / (c d)) / (d - b) > 0` and then grows, asymptotically to `c e^{dt}`; without
resistant cells (`c = 0`) it decreases to `0`, and when `c d ≥ a |b|` it increases from the start.
When `0 < c d < a |b|`, the values of `V` on an interval `[0, T]` with `T > t*`, which contains
both the decline and the regrowth, determine the initial resistant fraction `c / (a + c)` and the
rates `b` and `d` among all parameters `a' > 0`, `b' < 0`, `c' ≥ 0` and `d' > 0`.

## Main definitions and results

* `totalSize`: the total size `V(t) = a e^{bt} + c e^{dt}` of the tumour.
* `totalSize_spec`: for `0 < a`, `b < 0`, `0 ≤ c` and `0 < d`, the formula and the decrease to `0`
  when `c = 0`, strict convexity on `[0, ∞)`, the nadir at `t*` and the relapse when
  `0 < c d < a |b|`, the increase from the start when `c d ≥ a |b|`, and, when
  `0 < c d < a |b|`, the identifiability of `c / (a + c)`, `b` and `d` from `V` on an interval
  `[0, T]` with `T > t*`.

## References

* S. Misale, I. Bozic, J. Tong et al., "Vertical suppression of the EGFR pathway prevents onset of
  resistance in colorectal cancers", *Nature Communications* 6 (2015), 8305, Results,
  "Mathematical modelling of drug resistance in PDX" and "Mathematical modelling of drug
  resistance in cell models", Equation (1). https://doi.org/10.1038/ncomms9305
-/

namespace Domains.Biology.CancerGenomics.BiexponentialResistance

open Asymptotics Filter Real Set Topology

/-- **Biexponential model of sensitive and pre-existing resistant cells** (Misale et al. 2015,
Results, "Mathematical modelling of drug resistance in PDX", Equation (1)). At the start of a
constant-effect treatment (`t = 0`) a tumour contains sensitive cells of total size `a > 0` and
resistant cells of total size `c ≥ 0` (volumes, or cell numbers). Each subpopulation grows
deterministically and exponentially and independently of the other, the sensitive cells at net
rate `b < 0` and the resistant cells at net rate `d > 0` (per unit of time). The total size at time
`t ≥ 0` is

`V(t) = a * exp (b * t) + c * exp (d * t)`,

and a treatment against which no resistant cells pre-exist corresponds to `c = 0`,
`V(t) = a * exp (b * t)`. The definition is evaluated at any real parameters and times. Under the
hypotheses `0 < a`, `b < 0`, `0 ≤ c` and `0 < d`, `totalSize_spec` proves that `V` is strictly
convex on `[0, ∞)`; that, if `0 < c * d < a * |b|`, `V` has a unique minimum on `[0, ∞)` at
`t* = log (a * |b| / (c * d)) / (d - b) > 0`, after which it grows and is asymptotically
equivalent to `c * exp (d * t)`; that, if `c = 0`, `V(t) = a * exp (b * t)` decreases strictly to
`0`; that, if `c * d ≥ a * |b|`, `V` is strictly increasing on `[0, ∞)`; and that, if
`0 < c * d < a * |b|`, the values of `V` on any interval `[0, T]` with `T > t*` determine the
initial resistant fraction `c / (a + c)` and the rates `b` and `d` among all parameters `a' > 0`,
`b' < 0`, `c' ≥ 0` and `d' > 0`. -/
@[expose] public noncomputable def totalSize (a b c d t : ℝ) : ℝ :=
  a * exp (b * t) + c * exp (d * t)

private theorem hasDerivAt_totalSize (a b c d t : ℝ) :
    HasDerivAt (totalSize a b c d) (a * b * exp (b * t) + c * d * exp (d * t)) t := by
  have h₁ := (((hasDerivAt_id t).const_mul b).exp).const_mul a
  have h₂ := (((hasDerivAt_id t).const_mul d).exp).const_mul c
  convert h₁.add h₂ using 1
  · rfl
  · simp only [id, mul_one]
    ring

private theorem deriv_totalSize (a b c d : ℝ) :
    deriv (totalSize a b c d) = fun t ↦ a * b * exp (b * t) + c * d * exp (d * t) :=
  funext fun t ↦ (hasDerivAt_totalSize a b c d t).deriv

private theorem continuous_totalSize (a b c d : ℝ) : Continuous (totalSize a b c d) := by
  unfold totalSize
  fun_prop

private theorem analyticOnNhd_totalSize (a b c d : ℝ) :
    AnalyticOnNhd ℝ (totalSize a b c d) univ := by
  intro t _
  unfold totalSize
  fun_prop

/-- The derivative of `V`, factored as `e^{bt} (c d e^{(d - b) t} - a |b|)`. -/
private theorem deriv_totalSize_eq {a b c d : ℝ} (hb : b < 0) (t : ℝ) :
    deriv (totalSize a b c d) t = exp (b * t) * (c * d * exp ((d - b) * t) - a * |b|) := by
  simp only [deriv_totalSize]
  rw [abs_of_neg hb, show d * t = b * t + (d - b) * t by ring, exp_add]
  ring

/-- The nadir `t*` solves `c d e^{(d - b) t*} = a |b|`. -/
private theorem mul_exp_nadir {a b c d : ℝ} (ha : 0 < a) (hb : b < 0) (hcd : 0 < c * d)
    (hdb : 0 < d - b) :
    c * d * exp ((d - b) * (log (a * |b| / (c * d)) / (d - b))) = a * |b| := by
  rw [mul_div_cancel₀ _ hdb.ne', exp_log (div_pos (mul_pos ha (abs_pos.2 hb.ne)) hcd)]
  exact mul_div_cancel₀ _ hcd.ne'

/-- **Nadir, relapse and identifiability of the biexponential model** (the model of Misale et al.
2015, Results, Equation (1)). Let `V(t) = totalSize a b c d t = a * exp (b * t) + c * exp (d * t)`
with `0 < a`, `b < 0`, `0 ≤ c` and `0 < d`. Then:

1. without pre-existing resistant cells, `c = 0`, the total size is `V(t) = a * exp (b * t)`; it
   is strictly decreasing on `[0, ∞)` and tends to `0` as `t → ∞`, so there is no relapse;
2. `V` is strictly convex on `[0, ∞)`;
3. if `0 < c * d < a * |b|`, then `t* = log (a * |b| / (c * d)) / (d - b)` is positive and `V`
   has its unique minimum on `[0, ∞)` at `t*`: `V(t*) < V(t)` for every `t ≥ 0` with `t ≠ t*`;
   `V` is strictly decreasing on `[0, t*]` and strictly increasing on `[t*, ∞)`, and `V` is
   asymptotically equivalent to `c * exp (d * t)` as `t → ∞`;
4. if `c * d ≥ a * |b|`, then `V` is strictly increasing on `[0, ∞)`;
5. if `0 < c * d < a * |b|`, then a time course of `V` that contains both the decline and the
   regrowth determines the initial resistant fraction `c / (a + c)` and the rates `b` and `d`:
   for any `a' > 0`, `b' < 0`, `c' ≥ 0`, `d' > 0` and `T > t*`, if
   `totalSize a' b' c' d' t = V(t)` for every `t ∈ [0, T]`, then `c' / (a' + c') = c / (a + c)`,
   `b' = b` and `d' = d`. -/
public theorem totalSize_spec {a b c d : ℝ} (ha : 0 < a) (hb : b < 0) (hc : 0 ≤ c) (hd : 0 < d) :
    (c = 0 → totalSize a b c d = (fun t ↦ a * exp (b * t)) ∧
      StrictAntiOn (totalSize a b c d) (Ici 0) ∧ Tendsto (totalSize a b c d) atTop (𝓝 0)) ∧
    StrictConvexOn ℝ (Ici 0) (totalSize a b c d) ∧
    (0 < c * d → c * d < a * |b| →
      let tStar := log (a * |b| / (c * d)) / (d - b)
      0 < tStar ∧ (∀ t, 0 ≤ t → t ≠ tStar → totalSize a b c d tStar < totalSize a b c d t) ∧
        StrictAntiOn (totalSize a b c d) (Icc 0 tStar) ∧
        StrictMonoOn (totalSize a b c d) (Ici tStar) ∧
        totalSize a b c d ~[atTop] fun t ↦ c * exp (d * t)) ∧
    (a * |b| ≤ c * d → StrictMonoOn (totalSize a b c d) (Ici 0)) ∧
    (0 < c * d → c * d < a * |b| → ∀ a' b' c' d' T : ℝ, 0 < a' → b' < 0 → 0 ≤ c' → 0 < d' →
      log (a * |b| / (c * d)) / (d - b) < T →
      EqOn (totalSize a' b' c' d') (totalSize a b c d) (Icc 0 T) →
      c' / (a' + c') = c / (a + c) ∧ b' = b ∧ d' = d) := by
  have hdb : 0 < d - b := by linarith
  have hab : 0 < a * |b| := mul_pos ha (abs_pos.2 hb.ne)
  have hcont := (continuous_totalSize a b c d).continuousOn (s := univ)
  -- On `0 < c * d`, the derivative changes sign exactly at `t*`.
  have hsign : 0 < c * d → ∀ t, (log (a * |b| / (c * d)) / (d - b) < t →
      0 < deriv (totalSize a b c d) t) ∧ (t < log (a * |b| / (c * d)) / (d - b) →
      deriv (totalSize a b c d) t < 0) := by
    intro hcd t
    have hmono : StrictMono fun s ↦ c * d * exp ((d - b) * s) - a * |b| := fun s s' h ↦ by
      have := exp_lt_exp.2 (mul_lt_mul_of_pos_left h hdb)
      simpa using mul_lt_mul_of_pos_left this hcd
    have h0 : c * d * exp ((d - b) * (log (a * |b| / (c * d)) / (d - b))) - a * |b| = 0 := by
      rw [mul_exp_nadir ha hb hcd hdb, sub_self]
    rw [deriv_totalSize_eq hb]
    refine ⟨fun h ↦ mul_pos (exp_pos _) (h0 ▸ hmono h), fun h ↦ ?_⟩
    exact mul_neg_of_pos_of_neg (exp_pos _) (h0 ▸ hmono h)
  refine ⟨fun hc0 ↦ ?_, ?_, fun hcd hlt ↦ ?_, fun hle ↦ ?_, fun hcd hlt ↦ ?_⟩
  · -- No pre-existing resistance.
    subst hc0
    have hV : totalSize a b 0 d = fun t ↦ a * exp (b * t) := by
      funext t
      simp [totalSize]
    refine ⟨hV, fun s _ t _ hst ↦ ?_, ?_⟩
    · rw [hV]
      exact mul_lt_mul_of_pos_left (exp_lt_exp.2 (mul_lt_mul_of_neg_left hst hb)) ha
    · rw [hV]
      simpa using (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hb)).const_mul a
  · -- Strict convexity: the derivative is strictly increasing.
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) (hcont.mono (subset_univ _))
      fun s _ t _ hst ↦ ?_
    simp only [deriv_totalSize]
    have h₁ : a * b * exp (b * s) < a * b * exp (b * t) :=
      mul_lt_mul_of_neg_left (exp_lt_exp.2 (mul_lt_mul_of_neg_left hst hb))
        (mul_neg_of_pos_of_neg ha hb)
    have h₂ : c * d * exp (d * s) ≤ c * d * exp (d * t) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_left hst.le hd.le))
        (mul_nonneg hc hd.le)
    linarith
  · -- Nadir and relapse.
    intro tStar
    have hc' : 0 < c := pos_of_mul_pos_left hcd hd.le
    have htStar : 0 < tStar :=
      div_pos (log_pos ((one_lt_div hcd).2 hlt)) hdb
    have hanti : StrictAntiOn (totalSize a b c d) (Icc 0 tStar) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 tStar) (hcont.mono (subset_univ _))
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      exact ((hsign hcd t).2 ht.2)
    have hmono : StrictMonoOn (totalSize a b c d) (Ici tStar) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici tStar) (hcont.mono (subset_univ _))
        fun t ht ↦ ?_
      rw [interior_Ici] at ht
      exact (hsign hcd t).1 ht
    refine ⟨htStar, fun t ht hne ↦ ?_, hanti, hmono, ?_⟩
    · rcases hne.lt_or_gt with h | h
      · exact hanti ⟨ht, h.le⟩ ⟨htStar.le, le_rfl⟩ h
      · exact hmono (le_refl tStar) h.le h
    · -- `V - c e^{dt} = a e^{bt}` is negligible against `c e^{dt}`.
      have ho : (fun t ↦ exp (b * t)) =o[atTop] fun t ↦ exp (d * t) := by
        rw [isLittleO_exp_comp_exp_comp]
        simpa [sub_mul] using tendsto_id.const_mul_atTop hdb
      refine ((ho.const_mul_left a).const_mul_right hc'.ne').congr_left fun t ↦ ?_
      simp [totalSize]
  · -- Increasing from the start.
    have hcd : 0 < c * d := hab.trans_le hle
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (hcont.mono (subset_univ _))
      fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [deriv_totalSize_eq hb]
    refine mul_pos (exp_pos _) (sub_pos.2 (hle.trans_lt ?_))
    simpa using mul_lt_mul_of_pos_left (one_lt_exp_iff.2 (mul_pos hdb ht)) hcd
  · -- Identifiability.
    intro a' b' c' d' T _ hb' _ _ hT hEq
    have hc' : 0 < c := pos_of_mul_pos_left hcd hd.le
    have hT₀ : 0 < T := (div_pos (log_pos ((one_lt_div hcd).2 hlt)) hdb).trans hT
    -- Agreement on `[0, T]` gives agreement everywhere, by analyticity.
    have hall : totalSize a' b' c' d' = totalSize a b c d := by
      refine (analyticOnNhd_totalSize a' b' c' d').eq_of_eventuallyEq
        (analyticOnNhd_totalSize a b c d) (z₀ := T / 2) ?_
      filter_upwards [Ioo_mem_nhds (half_pos hT₀) (half_lt_self hT₀)] with t ht
      exact hEq ⟨ht.1.le, ht.2.le⟩
    -- Dividing by `e^{dt}`: `h t = c' e^{(d' - d) t}` tends to `c`.
    set h : ℝ → ℝ := fun t ↦ a * exp ((b - d) * t) + c - a' * exp ((b' - d) * t) with hh
    have hkey : ∀ t, h t = c' * exp ((d' - d) * t) := by
      intro t
      have e : ∀ x, exp ((x - d) * t) * exp (d * t) = exp (x * t) := fun x ↦ by
        rw [← exp_add]
        congr 1
        ring
      have := congrFun hall t
      simp only [totalSize] at this
      apply mul_right_cancel₀ (exp_pos (d * t)).ne'
      simp only [hh]
      linear_combination a * e b - a' * e b' - c' * e d' - this
    have hlim : Tendsto h atTop (𝓝 c) := by
      have h₁ := (tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (sub_neg.2 (hb.trans hd)))).const_mul a
      have h₂ := (tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (sub_neg.2 (hb'.trans hd)))).const_mul a'
      simpa using (h₁.add_const c).sub h₂
    have hd' : d' = d := by
      have hshift : Tendsto (fun t ↦ h (t + 1)) atTop (𝓝 c) :=
        hlim.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
      have hscale : Tendsto (fun t ↦ h (t + 1)) atTop (𝓝 (exp (d' - d) * c)) := by
        refine (hlim.const_mul (exp (d' - d))).congr fun t ↦ ?_
        rw [hkey, hkey, mul_add, exp_add, mul_one]
        ring
      have h1 : exp (d' - d) * c = 1 * c := by
        rw [one_mul]
        exact tendsto_nhds_unique hscale hshift
      have := exp_eq_one_iff (d' - d) |>.1 (mul_right_cancel₀ hc'.ne' h1)
      linarith
    have hcc : c' = c := by
      refine tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦ ?_) hlim
      rw [hkey, hd', sub_self, zero_mul, exp_zero, mul_one]
    subst hd' hcc
    have hsens : ∀ t, a' * exp (b' * t) = a * exp (b * t) := fun t ↦ by
      have := congrFun hall t
      simp only [totalSize] at this
      linarith
    have haa : a' = a := by simpa using hsens 0
    subst haa
    have hbb := hsens 1
    simp only [mul_one] at hbb
    exact ⟨rfl, exp_injective (mul_left_cancel₀ ha.ne' hbb), rfl⟩

end Domains.Biology.CancerGenomics.BiexponentialResistance
