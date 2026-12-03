/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.Pharmacodynamics.EffectCompartment
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Identifiability of the plasma profile from two interstitial-fluid sites

When a drug moves between plasma and the interstitial fluid (ISF) only by passive exchange, the
ISF concentration $C$ at a site with rate constant $k > 0$ obeys $C' = k (C_P - C)$, the equation
of the effect compartment, and from a drug-free start it is the effect-compartment concentration
`MathlibExt.Biology.Biophysics.Pharmacodynamics.EffectCompartment.effectConc` with initial value
`0`. From one site the rate and the plasma profile $C_P$ cannot be recovered: for every other rate
$k'$, the plasma profile $C + C'/k'$ gives the same ISF profile. From two sites with different
rates whose ISF profiles differ, they can (`plasma_identifiable_from_two_isf_sites`).

## Conventions

A plasma profile vanishes for $t < 0$ and is continuous for $t \ge 0$ (`IsPlasmaProfile`); it may
jump at $t = 0$, as after an intravenous bolus. Continuity for $t \ge 0$ makes the plasma profile
the function $C + C'/k$ of the ISF profile at every $t > 0$, and at $t = 0$ by continuity, so two
parameter values that give the same output coincide as functions, not only almost everywhere.
"Uniquely identifiable" is `Set.InjOn` of the map from parameter values to outputs.

## Proof

Both sites give $C_P = C_i + C_i'/k_i$ for $t > 0$. If two parameter values give the same pair of
ISF profiles, then $(1/k_1 - 1/k_1') C_1' = (1/k_2 - 1/k_2') C_2'$, so the same relation holds
between $C_1$ and $C_2$, which vanish at $0$. Unless both coefficients vanish, one of $C_1$ and
$C_2$ is then a multiple of the other, and $C_1 - C_2 = C_2'/k_2 - C_1'/k_1$ forces $C_1 = C_2$,
by uniqueness for $D' = c D$ with $D(0) = 0$, which contradicts $C_1 \ne C_2$. So the rates agree,
and with them the plasma profiles. Each uniqueness step is the fundamental theorem of calculus for a
function differentiable outside a countable set
(`MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le`). The source argues with Laplace
transforms instead.

## References

* M. K. Erdal, T. E. Kippin, J. P. Hespanha and K. W. Plaxco, *Methods of estimating plasma
  pharmacokinetics from minimally invasive, high temporal resolution measurements of interstitial
  fluid drug concentrations*, Clin. Transl. Sci. 18 (2025), e70248, Eq. (2), Definition 2 and
  Theorem 2, with the proof of Theorem 2 in its Supporting Information, Eqs. (S16)–(S20).
-/

@[expose] public section

open Real Set MeasureTheory
open MathlibExt.Biology.Biophysics.Pharmacodynamics.EffectCompartment
  (effectConc effectConc_nonneg effectConc_zero effectConc_zero_input hasDerivAt_effectConc)

namespace Domains.Biology.Biophysics.InterstitialFluid

-- The plasma profiles of the model: zero before time `0` and continuous for `t ≥ 0`, so that a
-- jump at `t = 0`, as after an intravenous bolus, is allowed.
def IsPlasmaProfile (CP : ℝ → ℝ) : Prop :=
  (∀ t < 0, CP t = 0) ∧ ContinuousOn CP (Ici 0)

namespace IsPlasmaProfile

variable {CP : ℝ → ℝ}

/- A plasma profile is the indicator of `Ici 0` times a continuous function. -/
private theorem eq_indicator (hCP : IsPlasmaProfile CP) :
    CP = (Ici 0).indicator (fun t => CP (max t 0)) := by
  funext t
  rcases le_or_gt 0 t with ht | ht
  · rw [indicator_of_mem (show t ∈ Ici (0 : ℝ) from ht), max_eq_left ht]
  · rw [indicator_of_notMem (show t ∉ Ici (0 : ℝ) from not_le.mpr ht), hCP.1 t ht]

private theorem intervalIntegrable (hCP : IsPlasmaProfile CP) (a b : ℝ) :
    IntervalIntegrable CP volume a b := by
  have hg : Continuous (fun t => CP (max t 0)) :=
    hCP.2.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
  rw [hCP.eq_indicator, intervalIntegrable_iff]
  exact (intervalIntegrable_iff.mp (hg.intervalIntegrable a b)).indicator measurableSet_Ici

end IsPlasmaProfile

variable {k : ℝ} {CP : ℝ → ℝ}

/- The ISF profile vanishes up to time `0`. -/
private theorem effectConc_eq_zero_of_nonpos (hCP : IsPlasmaProfile CP) {t : ℝ} (ht : t ≤ 0) :
    effectConc k 0 CP t = 0 := by
  unfold effectConc MathlibExt.Biology.Dynamics.FeedForwardLoop.relaxation
  rw [zero_mul, zero_add]
  refine intervalIntegral.integral_zero_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (0 : ℝ))] with s hs hmem
  rw [uIoc_of_ge ht] at hmem
  have hs0 : s < 0 := lt_of_le_of_ne hmem.2 hs
  simp [hCP.1 s hs0]

/- The ISF profile is continuous: it is `exp (-k t)` times a primitive. -/
private theorem continuous_effectConc (hCP : IsPlasmaProfile CP) :
    Continuous (effectConc k 0 CP) := by
  have hfac : effectConc k 0 CP =
      fun t => exp (-k * t) * ∫ s in 0..t, exp (k * s) * (k * CP s) := by
    funext t
    unfold effectConc MathlibExt.Biology.Dynamics.FeedForwardLoop.relaxation
    rw [zero_mul, zero_add, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hexp : exp (-k * (t - s)) = exp (-k * t) * exp (k * s) := by
      rw [← exp_add]
      ring_nf
    simp only [hexp]
    ring
  have hint : ∀ a b, IntervalIntegrable (fun s => exp (k * s) * (k * CP s)) volume a b :=
    fun a b => ((hCP.intervalIntegrable a b).const_mul k).continuousOn_mul
      (Continuous.continuousOn (by fun_prop))
  rw [hfac]
  exact Continuous.mul (by fun_prop) (intervalIntegral.continuous_primitive hint 0)

/- At every `t > 0` the ISF profile solves `C' = k (C_P - C)`. -/
private theorem hasDerivAt_effectConc_of_pos (hCP : IsPlasmaProfile CP) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (effectConc k 0 CP) (k * (CP t - effectConc k 0 CP t)) t :=
  hasDerivAt_effectConc hCP.intervalIntegrable (hCP.2.continuousAt (Ici_mem_nhds ht))

/- Uniqueness for `D' = c D` from `D 0 = 0`: by the fundamental theorem of calculus for
`exp (-c t) * D t`, whose derivative vanishes outside the countable set `S`. -/
private theorem eq_zero_of_hasDerivAt_eq_mul {c : ℝ} {D : ℝ → ℝ} {S : Set ℝ} (hS : S.Countable)
    (hcont : ContinuousOn D (Ici 0)) (h0 : D 0 = 0)
    (hD : ∀ t, 0 < t → t ∉ S → HasDerivAt D (c * D t) t) {T : ℝ} (hT : 0 ≤ T) : D T = 0 := by
  have hg : ∀ s ∈ Ioo 0 T \ S, HasDerivAt (fun y => exp (-c * y) * D y) 0 s := by
    intro s hs
    have he : HasDerivAt (fun y => exp (-c * y)) (exp (-c * s) * (-c)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-c)).exp
    exact (he.mul (hD s hs.1.1 hs.2)).congr_deriv (by ring)
  have hcg : ContinuousOn (fun y => exp (-c * y) * D y) (Icc 0 T) :=
    (Continuous.continuousOn (by fun_prop)).mul (hcont.mono Icc_subset_Ici_self)
  have hftc := integral_eq_of_hasDerivAt_off_countable_of_le _ (fun _ => (0 : ℝ)) hT hS hcg hg
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, h0, mul_zero, sub_zero] at hftc
  exact (mul_eq_zero.mp hftc.symm).resolve_left (exp_pos _).ne'

/- A function that is continuous for `t ≥ 0`, vanishes at `0` and solves `D' = k (C_P - D)` at
every `t > 0` outside a countable set is the ISF profile for `t ≥ 0`. -/
private theorem eq_effectConc_of_hasDerivAt {C : ℝ → ℝ} {S : Set ℝ} (hCP : IsPlasmaProfile CP)
    (hS : S.Countable) (hcont : ContinuousOn C (Ici 0)) (h0 : C 0 = 0)
    (hC : ∀ t, 0 < t → t ∉ S → HasDerivAt C (k * (CP t - C t)) t) {T : ℝ} (hT : 0 ≤ T) :
    C T = effectConc k 0 CP T := by
  have h := eq_zero_of_hasDerivAt_eq_mul (c := -k) (D := fun t => C t - effectConc k 0 CP t) hS
    (hcont.sub (continuous_effectConc (k := k) hCP).continuousOn)
    (by simp [h0, effectConc_zero])
    (fun t ht htS => ((hC t ht htS).sub (hasDerivAt_effectConc_of_pos hCP ht)).congr_deriv
      (by ring)) hT
  exact sub_eq_zero.mp h

/- A plasma profile whose ISF profile vanishes is zero: at every `t > 0`, `0 = k C_P(t)`. -/
private theorem eq_zero_of_effectConc_eq_zero (hk : k ≠ 0) (hCP : IsPlasmaProfile CP)
    (h : effectConc k 0 CP = 0) : CP = 0 := by
  have hpos : EqOn CP (fun _ => 0) (Ioi 0) := fun t ht => by
    have hd := hasDerivAt_effectConc_of_pos (k := k) hCP ht
    rw [h] at hd
    have h0 := hd.unique (hasDerivAt_const t (0 : ℝ))
    simpa [hk] using h0
  have hnn : EqOn CP (fun _ => 0) (Ici 0) :=
    hpos.of_subset_closure hCP.2 continuousOn_const Ioi_subset_Ici_self (closure_Ioi 0).ge
  funext t
  rcases lt_or_ge t 0 with ht | ht
  · exact hCP.1 t ht
  · exact hnn ht

/- One site: for `k' > 0`, the plasma profile `(k / k') C_P + (1 - k / k') C`, where `C` is the
ISF profile of `C_P` at rate `k`, has the ISF profile `C` at rate `k'`, since
`k' (C_P' - C) = k (C_P - C)`; it is nonnegative when `C_P` is and `0 < k ≤ k'`. -/
private theorem one_site_partner {k' : ℝ} (hk' : 0 < k') (hCP : IsPlasmaProfile CP) :
    IsPlasmaProfile (fun t => k / k' * CP t + (1 - k / k') * effectConc k 0 CP t) ∧
    effectConc k' 0 (fun t => k / k' * CP t + (1 - k / k') * effectConc k 0 CP t) =
      effectConc k 0 CP ∧
    (0 < k → k ≤ k' → (∀ t, 0 ≤ CP t) →
      ∀ t, 0 ≤ k / k' * CP t + (1 - k / k') * effectConc k 0 CP t) := by
  have hE : Continuous (effectConc k 0 CP) := continuous_effectConc hCP
  have hk'0 : k' ≠ 0 := hk'.ne'
  have hadm : IsPlasmaProfile (fun t => k / k' * CP t + (1 - k / k') * effectConc k 0 CP t) := by
    refine ⟨fun t ht => ?_, ?_⟩
    · simp only [hCP.1 t ht, effectConc_eq_zero_of_nonpos hCP ht.le, mul_zero, add_zero]
    · exact (continuousOn_const.mul hCP.2).add (continuousOn_const.mul hE.continuousOn)
  refine ⟨hadm, funext fun t => ?_, fun hk hkk' hnn t => ?_⟩
  · rcases le_or_gt 0 t with ht | ht
    · refine (eq_effectConc_of_hasDerivAt hadm countable_empty hE.continuousOn
        (effectConc_zero k 0 CP) (fun s hs _ => ?_) ht).symm
      refine (hasDerivAt_effectConc_of_pos hCP hs).congr_deriv ?_
      field_simp
      ring
    · rw [effectConc_eq_zero_of_nonpos hadm ht.le, effectConc_eq_zero_of_nonpos hCP ht.le]
  · have hC : 0 ≤ effectConc k 0 CP t := by
      rcases lt_or_ge t 0 with ht | ht
      · rw [effectConc_eq_zero_of_nonpos hCP ht.le]
      · exact effectConc_nonneg hk le_rfl ht fun s _ => hnn s
    exact add_nonneg (mul_nonneg (div_nonneg hk.le hk'.le) (hnn t))
      (mul_nonneg (sub_nonneg.mpr ((div_le_one₀ hk').mpr hkk')) hC)

/- The core of the two-site argument. Let `C₁, C₂` be continuous for `t ≥ 0`, vanish at `0` and
have derivatives `d₁, d₂` at every `t > 0`, where `C₁ + u₁ d₁ = C₂ + u₂ d₂` and `a d₁ = b d₂`
with `b ≠ 0`. Then `C₂ = (a / b) C₁` for `t ≥ 0`, and the first relation forces `C₁ = C₂` there. -/
private theorem eq_of_two_site {C₁ C₂ d₁ d₂ : ℝ → ℝ} {u₁ u₂ a b : ℝ}
    (hc₁ : ContinuousOn C₁ (Ici 0)) (hc₂ : ContinuousOn C₂ (Ici 0)) (h₁ : C₁ 0 = 0)
    (h₂ : C₂ 0 = 0) (hd₁ : ∀ t, 0 < t → HasDerivAt C₁ (d₁ t) t)
    (hd₂ : ∀ t, 0 < t → HasDerivAt C₂ (d₂ t) t)
    (h : ∀ t, 0 < t → C₁ t + u₁ * d₁ t = C₂ t + u₂ * d₂ t)
    (hab : ∀ t, 0 < t → a * d₁ t = b * d₂ t) (hb : b ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    C₁ T = C₂ T := by
  set l := a / b with hl
  have hd : ∀ t, 0 < t → d₂ t = l * d₁ t := fun t ht => by
    rw [hl, div_mul_eq_mul_div, eq_div_iff hb, hab t ht, mul_comm]
  have hC : ∀ t, 0 ≤ t → C₂ t = l * C₁ t := fun t ht => sub_eq_zero.mp
    (eq_zero_of_hasDerivAt_eq_mul (c := 0) (D := fun t => C₂ t - l * C₁ t) countable_empty
      (hc₂.sub (continuousOn_const.mul hc₁)) (by simp [h₁, h₂])
      (fun s hs _ => ((hd₂ s hs).sub ((hd₁ s hs).const_mul l)).congr_deriv
        (by rw [hd s hs]; ring)) ht)
  have hrel : ∀ t, 0 < t → (1 - l) * C₁ t = (l * u₂ - u₁) * d₁ t := fun t ht => by
    have := h t ht
    rw [hC t ht.le, hd t ht] at this
    linear_combination this
  have hz : ∀ t, 0 ≤ t → (1 - l) * C₁ t = 0 := by
    by_cases hμ : l * u₂ - u₁ = 0
    · intro t ht
      rcases ht.eq_or_lt with rfl | ht'
      · rw [h₁, mul_zero]
      · rw [hrel t ht', hμ, zero_mul]
    · intro t ht
      have h0 : C₁ t = 0 := eq_zero_of_hasDerivAt_eq_mul (c := (1 - l) / (l * u₂ - u₁))
        countable_empty hc₁ h₁ (fun s hs _ => (hd₁ s hs).congr_deriv (by
          rw [div_mul_eq_mul_div, eq_div_iff hμ, hrel s hs]
          ring)) ht
      rw [h0, mul_zero]
  rw [hC T hT]
  rcases mul_eq_zero.mp (hz T hT) with hl1 | hC0
  · rw [show l = 1 by linarith, one_mul]
  · rw [hC0, mul_zero]

/-- **Identifiability of the plasma concentration profile from two interstitial-fluid sites.**
Let the plasma profiles be the functions $C_P$ of time that vanish for $t < 0$ and are continuous
for $t \ge 0$ (a jump at $t = 0$, as after an intravenous bolus, is allowed). For a rate constant
$k$, let $C$ be the effect-compartment concentration `effectConc k 0 CP`, that is,
$C(t) = \int_0^t e^{-k (t - s)} k \, C_P(s) \, ds$. Call parameter values uniquely identifiable
from an output when any two distinct values give distinct outputs (`Set.InjOn`). Then:

1. $C$ is the interstitial-fluid (ISF) profile of a site that exchanges passively with plasma at
   rate $k$ from a drug-free start: it vanishes for $t \le 0$, is continuous and has derivative
   $k (C_P(t) - C(t))$ at every $t > 0$; and every function $D$ that is continuous for $t \ge 0$,
   has $D(0) = 0$ and has derivative $k (C_P(t) - D(t))$ at every $t > 0$ outside a countable set
   equals $C$ for $t \ge 0$.
2. One site: for $k, k' > 0$, the profile $C_P' = \frac{k}{k'} C_P + (1 - \frac{k}{k'}) C$,
   which is $C + C'/k'$ for $t > 0$, is a plasma profile whose ISF profile at rate $k'$ is $C$,
   and it is nonnegative when $C_P$ is and $k \le k'$. So the pair $(k, C_P)$, with $k > 0$, is
   not uniquely identifiable from $C$, at either site, even among the nonnegative plasma profiles
   whose ISF profile is not zero.
3. Two sites: let $C_1$ and $C_2$ be the ISF profiles at rates $k_1$ and $k_2$. Among the
   parameter values $(k_1, k_2, C_P)$ with $k_1, k_2 > 0$, $k_1 \ne k_2$ and $C_1 \ne C_2$, the
   parameters are uniquely identifiable from the pair $(C_1, C_2)$: two such values that give the
   same pair coincide.
4. $C_P = 0$ gives $C_1 = C_2 = 0$ for every pair of rates, and for $k_1, k_2 > 0$ with
   $k_1 \ne k_2$, the profiles differ, $C_1 \ne C_2$, exactly when $C_P \ne 0$.

Source: M. K. Erdal, T. E. Kippin, J. P. Hespanha and K. W. Plaxco, *Methods of estimating plasma
pharmacokinetics from minimally invasive, high temporal resolution measurements of interstitial
fluid drug concentrations*, Clin. Transl. Sci. 18 (2025), e70248: Eq. (2), Definition 2 and
Theorem 2, proved in its Supporting Information with Laplace transforms, Eqs. (S16)–(S20). The
first statement of Theorem 2 is item 2, through the profile of (S17), and its second statement is
item 3. -/
theorem plasma_identifiable_from_two_isf_sites :
    (∀ (k : ℝ) (CP : ℝ → ℝ), IsPlasmaProfile CP →
      (∀ t ≤ 0, effectConc k 0 CP t = 0) ∧ Continuous (effectConc k 0 CP) ∧
      (∀ t, 0 < t → HasDerivAt (effectConc k 0 CP) (k * (CP t - effectConc k 0 CP t)) t) ∧
      ∀ (D : ℝ → ℝ) (S : Set ℝ), S.Countable → ContinuousOn D (Ici 0) → D 0 = 0 →
        (∀ t, 0 < t → t ∉ S → HasDerivAt D (k * (CP t - D t)) t) →
        ∀ t, 0 ≤ t → D t = effectConc k 0 CP t) ∧
    (∀ (k k' : ℝ) (CP : ℝ → ℝ), 0 < k → 0 < k' → IsPlasmaProfile CP →
      let CP' := fun t => k / k' * CP t + (1 - k / k') * effectConc k 0 CP t
      IsPlasmaProfile CP' ∧ effectConc k' 0 CP' = effectConc k 0 CP ∧
        (k ≤ k' → (∀ t, 0 ≤ CP t) → ∀ t, 0 ≤ CP' t)) ∧
    ¬ InjOn (fun p : ℝ × (ℝ → ℝ) => effectConc p.1 0 p.2)
      {p | 0 < p.1 ∧ IsPlasmaProfile p.2 ∧ (∀ t, 0 ≤ p.2 t) ∧ effectConc p.1 0 p.2 ≠ 0} ∧
    InjOn (fun p : ℝ × ℝ × (ℝ → ℝ) => (effectConc p.1 0 p.2.2, effectConc p.2.1 0 p.2.2))
      {p | 0 < p.1 ∧ 0 < p.2.1 ∧ IsPlasmaProfile p.2.2 ∧ p.1 ≠ p.2.1 ∧
        effectConc p.1 0 p.2.2 ≠ effectConc p.2.1 0 p.2.2} ∧
    (∀ k₁ k₂ : ℝ, effectConc k₁ 0 0 = 0 ∧ effectConc k₂ 0 0 = 0) ∧
    ∀ (k₁ k₂ : ℝ) (CP : ℝ → ℝ), 0 < k₁ → 0 < k₂ → k₁ ≠ k₂ → IsPlasmaProfile CP →
      (effectConc k₁ 0 CP ≠ effectConc k₂ 0 CP ↔ CP ≠ 0) := by
  refine ⟨fun k CP hCP => ⟨fun t ht => effectConc_eq_zero_of_nonpos hCP ht,
    continuous_effectConc hCP, fun t ht => hasDerivAt_effectConc_of_pos hCP ht,
    fun D S hS hcont h0 hD t ht => eq_effectConc_of_hasDerivAt hCP hS hcont h0 hD ht⟩,
    ?_, ?_, ?_, fun k₁ k₂ => ⟨funext fun t => effectConc_zero_input k₁ t,
      funext fun t => effectConc_zero_input k₂ t⟩, ?_⟩
  · -- One site: the matching plasma profile at another rate.
    intro k k' CP hk hk' hCP
    obtain ⟨hadm, hout, hnn⟩ := one_site_partner (k := k) hk' hCP
    exact ⟨hadm, hout, hnn hk⟩
  · -- One site: a nonzero step of plasma concentration at rate `1`, and its partner at rate `2`.
    intro hinj
    have hCP₀ : IsPlasmaProfile fun t : ℝ => if t < 0 then (0 : ℝ) else 1 := by
      refine ⟨fun t ht => ite_eq_left ht, (continuousOn_const (c := (1 : ℝ))).congr fun t ht => ?_⟩
      exact ite_eq_right (not_lt.mpr ht)
    have hnn₀ : ∀ t : ℝ, 0 ≤ if t < 0 then (0 : ℝ) else 1 := fun t => by
      split_ifs <;> norm_num
    have hne₀ : effectConc 1 0 (fun t : ℝ => if t < 0 then (0 : ℝ) else 1) ≠ 0 := fun h => by
      have h0 := congrFun (eq_zero_of_effectConc_eq_zero one_ne_zero hCP₀ h) 0
      norm_num at h0
    obtain ⟨hadm, hout, hnn⟩ := one_site_partner (k := 1) two_pos hCP₀
    have h := hinj (show ((1, _) : ℝ × (ℝ → ℝ)) ∈ _ from ⟨one_pos, hCP₀, hnn₀, hne₀⟩)
      (show ((2, _) : ℝ × (ℝ → ℝ)) ∈ _ from
        ⟨two_pos, hadm, hnn one_pos one_le_two hnn₀, hout.symm ▸ hne₀⟩) hout.symm
    have h12 := congrArg Prod.fst h
    norm_num at h12
  · -- Two sites: identifiability.
    rintro ⟨k₁, k₂, CP⟩ ⟨hk₁, hk₂, hCP, -, hne⟩ ⟨k₁', k₂', CP'⟩ ⟨hk₁', hk₂', hCP', -, -⟩ hout
    dsimp only at hk₁ hk₂ hCP hne hk₁' hk₂' hCP'
    simp only [Prod.mk.injEq] at hout ⊢
    obtain ⟨h₁, h₂⟩ := hout
    have hk₁0 : k₁ ≠ 0 := hk₁.ne'
    have hk₂0 : k₂ ≠ 0 := hk₂.ne'
    have hk₁0' : k₁' ≠ 0 := hk₁'.ne'
    have hk₂0' : k₂' ≠ 0 := hk₂'.ne'
    -- Each site's derivative, read with either parameter value.
    have hD₁ : ∀ t, 0 < t → k₁ * (CP t - effectConc k₁ 0 CP t) =
        k₁' * (CP' t - effectConc k₁ 0 CP t) := fun t ht => by
      have h := hasDerivAt_effectConc_of_pos (k := k₁') hCP' ht
      rw [← h₁] at h
      exact (hasDerivAt_effectConc_of_pos hCP ht).unique h
    have hD₂ : ∀ t, 0 < t → k₂ * (CP t - effectConc k₂ 0 CP t) =
        k₂' * (CP' t - effectConc k₂ 0 CP t) := fun t ht => by
      have h := hasDerivAt_effectConc_of_pos (k := k₂') hCP' ht
      rw [← h₂] at h
      exact (hasDerivAt_effectConc_of_pos hCP ht).unique h
    -- `C_P = C_i + C_i' / k_i` and `C_P' = C_i + C_i' / k_i'` for `t > 0`.
    have hrel : ∀ t, 0 < t →
        effectConc k₁ 0 CP t + k₁⁻¹ * (k₁ * (CP t - effectConc k₁ 0 CP t)) =
          effectConc k₂ 0 CP t + k₂⁻¹ * (k₂ * (CP t - effectConc k₂ 0 CP t)) := fun t _ => by
      rw [inv_mul_cancel_left₀ hk₁0, inv_mul_cancel_left₀ hk₂0]
      ring
    have hrel' : ∀ t, 0 < t →
        effectConc k₁ 0 CP t + k₁'⁻¹ * (k₁ * (CP t - effectConc k₁ 0 CP t)) =
          effectConc k₂ 0 CP t + k₂'⁻¹ * (k₂ * (CP t - effectConc k₂ 0 CP t)) := fun t ht => by
      rw [hD₁ t ht, hD₂ t ht, inv_mul_cancel_left₀ hk₁0', inv_mul_cancel_left₀ hk₂0']
      ring
    have hab : ∀ t, 0 < t → (k₁⁻¹ - k₁'⁻¹) * (k₁ * (CP t - effectConc k₁ 0 CP t)) =
        (k₂⁻¹ - k₂'⁻¹) * (k₂ * (CP t - effectConc k₂ 0 CP t)) := fun t ht => by
      linear_combination hrel t ht - hrel' t ht
    have hc₁ := (continuous_effectConc (k := k₁) hCP).continuousOn (s := Ici 0)
    have hc₂ := (continuous_effectConc (k := k₂) hCP).continuousOn (s := Ici 0)
    have hd₁ : ∀ t, 0 < t → HasDerivAt (effectConc k₁ 0 CP)
        (k₁ * (CP t - effectConc k₁ 0 CP t)) t := fun t ht => hasDerivAt_effectConc_of_pos hCP ht
    have hd₂ : ∀ t, 0 < t → HasDerivAt (effectConc k₂ 0 CP)
        (k₂ * (CP t - effectConc k₂ 0 CP t)) t := fun t ht => hasDerivAt_effectConc_of_pos hCP ht
    -- The two profiles differ at some `t ≥ 0`, as both vanish for `t < 0`.
    obtain ⟨t₀, ht₀, hne₀⟩ : ∃ t, 0 ≤ t ∧ effectConc k₁ 0 CP t ≠ effectConc k₂ 0 CP t := by
      by_contra hcon
      push Not at hcon
      exact hne (funext fun t => (le_or_gt 0 t).elim (hcon t) fun ht =>
        (effectConc_eq_zero_of_nonpos hCP ht.le).trans
          (effectConc_eq_zero_of_nonpos hCP ht.le).symm)
    have hb : k₂⁻¹ - k₂'⁻¹ = 0 := by
      by_contra hb
      exact hne₀ (eq_of_two_site hc₁ hc₂ (effectConc_zero k₁ 0 CP) (effectConc_zero k₂ 0 CP)
        hd₁ hd₂ hrel hab hb ht₀)
    have ha : k₁⁻¹ - k₁'⁻¹ = 0 := by
      by_contra ha
      exact hne₀ (eq_of_two_site hc₂ hc₁ (effectConc_zero k₂ 0 CP) (effectConc_zero k₁ 0 CP)
        hd₂ hd₁ (fun t ht => (hrel t ht).symm) (fun t ht => (hab t ht).symm) ha ht₀).symm
    obtain rfl : k₁ = k₁' := inv_injective (sub_eq_zero.mp ha)
    obtain rfl : k₂ = k₂' := inv_injective (sub_eq_zero.mp hb)
    refine ⟨rfl, rfl, ?_⟩
    -- With the same rates, the plasma profiles agree for `t > 0`, hence everywhere.
    have hpos : EqOn CP CP' (Ioi 0) := fun t ht => by
      have := mul_left_cancel₀ hk₁0 (hD₁ t ht)
      linarith
    have hnn : EqOn CP CP' (Ici 0) :=
      hpos.of_subset_closure hCP.2 hCP'.2 Ioi_subset_Ici_self (closure_Ioi 0).ge
    funext t
    rcases lt_or_ge t 0 with ht | ht
    · rw [hCP.1 t ht, hCP'.1 t ht]
    · exact hnn ht
  · -- For `k₁ ≠ k₂`, the profiles differ exactly when the plasma profile is not zero.
    intro k₁ k₂ CP hk₁ _ hk hCP
    constructor
    · rintro hne rfl
      exact hne ((funext fun t => effectConc_zero_input k₁ t).trans
        (funext fun t => effectConc_zero_input k₂ t).symm)
    · intro hCP0 heq
      apply hCP0
      have hCPeq : ∀ t, 0 < t → CP t = effectConc k₁ 0 CP t := fun t ht => by
        have h2 := hasDerivAt_effectConc_of_pos (k := k₂) hCP ht
        rw [← heq] at h2
        have h3 : (k₁ - k₂) * (CP t - effectConc k₁ 0 CP t) = 0 := by
          linear_combination (hasDerivAt_effectConc_of_pos hCP ht).unique h2
        rcases mul_eq_zero.mp h3 with h | h
        · exact absurd (sub_eq_zero.mp h) hk
        · linarith
      have hC0 : ∀ t, 0 ≤ t → effectConc k₁ 0 CP t = 0 := fun t ht =>
        eq_zero_of_hasDerivAt_eq_mul (c := 0) countable_empty
          (continuous_effectConc hCP).continuousOn (effectConc_zero k₁ 0 CP)
          (fun s hs _ => (hasDerivAt_effectConc_of_pos hCP hs).congr_deriv
            (by rw [← hCPeq s hs]; ring)) ht
      refine eq_zero_of_effectConc_eq_zero hk₁.ne' hCP (funext fun t => ?_)
      rcases lt_or_ge t 0 with ht | ht
      · exact effectConc_eq_zero_of_nonpos hCP ht.le
      · exact hC0 t ht

end Domains.Biology.Biophysics.InterstitialFluid
