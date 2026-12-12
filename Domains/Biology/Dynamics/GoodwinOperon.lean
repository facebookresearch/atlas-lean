/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Goodwin operon dynamics with state-dependent delays

Threshold and differential-equation predicates for the operon model with state-dependent
transcription and translation delays, with delay bounds and Goodwin specializations.
`IsFeedback` characterizes the free-operator fraction, `HasThresholdDelays` the threshold
conditions on the delays, and `HasDynamics` and `HasGoodwinDynamics` the operon and Goodwin
equations as right derivatives. The main theorem `goodwinOperon_model_and_reductions`
proves three reductions: positive lower and upper bounds on the velocities at
nonnegative arguments give, for every `t ≥ 0`, the delay bounds
`aM / vMmax ≤ τM(t) ≤ aM / vMmin` and `aI / vImax ≤ τI(t) ≤ aI / vImin`, via
monotonicity of the interval integral against the constant bounds; constant positive
velocities give positive constant delays with velocity ratios one, and with zero growth
the operon equations hold exactly when the constant-delay Goodwin equations hold; the
Goodwin equations with zero delays are the instantaneous model with `F = βM f`.

Source: T. Gedeon, A. R. Humphries, M. C. Mackey, H.-O. Walther and Z. Wang,
"Operon dynamics with state dependent transcription and/or translation delays",
J. Math. Biol. 84 (2022), article 2, Sections 2.1–2.5, Equations (2.1)–(2.22), Table 1,
https://doi.org/10.1007/s00285-021-01693-0.
-/

@[expose] public section

namespace WantedExt.Biology.GoodwinOperonWanted

open MeasureTheory Set

/-- `f` is a free-operator fraction with real Hill exponent `n > 1` and binding constant
`K₁ ≥ 0`: for every `x ≥ 0`, either `f x = (1 + K₁ xⁿ) / (1 + K xⁿ)` with `K₁ < K` (a repressible
operon) or `f x = (1 + K₁ xⁿ) / (K + K₁ xⁿ)` with `K > 1` (an inducible operon). The values of
`f` at negative arguments are not constrained. -/
def IsFeedback (f : ℝ → ℝ) (K K₁ n : ℝ) : Prop :=
  0 ≤ K₁ ∧ 1 < n ∧
    ((K₁ < K ∧ ∀ x : ℝ, 0 ≤ x →
      f x = (1 + K₁ * Real.rpow x n) / (1 + K * Real.rpow x n)) ∨
    (1 < K ∧ ∀ x : ℝ, 0 ≤ x →
      f x = (1 + K₁ * Real.rpow x n) / (K + K₁ * Real.rpow x n)))

/-- The delays `τM` and `τI` meet the transcription and translation thresholds: for every
`t ≥ 0`, `aM = ∫_{t - τM(t)}^{t} vM(E(s)) ds` and `aI = ∫_{t - τI(t)}^{t} vI(M(s)) ds`, with
both integrands interval integrable on these intervals. -/
def HasThresholdDelays (aM aI : ℝ) (vM vI M E τM τI : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    IntervalIntegrable (fun s => vM (E s)) volume (t - τM t) t ∧
    aM = ∫ s in (t - τM t)..t, vM (E s) ∧
    IntervalIntegrable (fun s => vI (M s)) volume (t - τI t) t ∧
    aI = ∫ s in (t - τI t)..t, vI (M s)

/-- The operon equations with state-dependent delays and growth rate `μ`, as right derivatives
at every `t ≥ 0`:
`M'(t) = βM e^{-μ τM(t)} (vM(E(t)) / vM(E(t - τM(t)))) f(E(t - τM(t))) - (γM + μ) M(t)`,
`I'(t) = βI e^{-μ τI(t)} (vI(M(t)) / vI(M(t - τI(t)))) M(t - τI(t)) - (γI + μ) I(t)` and
`E'(t) = βE I(t) - (γE + μ) E(t)`. -/
def HasDynamics (μ βM βI βE γM γI γE : ℝ)
    (vM vI f M I E τM τI : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt M
      (βM * Real.exp (-μ * τM t) * (vM (E t) / vM (E (t - τM t))) *
        f (E (t - τM t)) - (γM + μ) * M t) (Ici t) t ∧
    HasDerivWithinAt I
      (βI * Real.exp (-μ * τI t) * (vI (M t) / vI (M (t - τI t))) *
        M (t - τI t) - (γI + μ) * I t) (Ici t) t ∧
    HasDerivWithinAt E (βE * I t - (γE + μ) * E t) (Ici t) t

/-- The Goodwin equations with delays `τM`, `τI` and no growth dilution, as right derivatives
at every `t ≥ 0`: `M'(t) = βM f(E(t - τM(t))) - γM M(t)`, `I'(t) = βI M(t - τI(t)) - γI I(t)` and
`E'(t) = βE I(t) - γE E(t)`. -/
def HasGoodwinDynamics (βM βI βE γM γI γE : ℝ)
    (f M I E τM τI : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt M (βM * f (E (t - τM t)) - γM * M t) (Ici t) t ∧
    HasDerivWithinAt I (βI * M (t - τI t) - γI * I t) (Ici t) t ∧
    HasDerivWithinAt E (βE * I t - γE * E t) (Ici t) t

/-- Delay bounds from a threshold integral: if `τ₀ ≥ 0`, `g` is interval integrable on
`[t - τ₀, t]`, `a` equals the integral of `g` over that interval, and `vmin ≤ g s ≤ vmax`
holds for every `s` with `0 < vmin`, then `a / vmax ≤ τ₀` and `τ₀ ≤ a / vmin`. Both bounds
follow from monotonicity of the interval integral against the constant functions `vmin`
and `vmax`, whose integrals evaluate to `τ₀ * vmin` and `τ₀ * vmax`. -/
private theorem delay_bounds_of_threshold {a τ₀ vmin vmax : ℝ} {g : ℝ → ℝ} {t : ℝ}
    (hτ : 0 ≤ τ₀) (hint : IntervalIntegrable g volume (t - τ₀) t)
    (heq : a = ∫ s in (t - τ₀)..t, g s)
    (hvmin : 0 < vmin) (hb : ∀ s : ℝ, vmin ≤ g s ∧ g s ≤ vmax) :
    a / vmax ≤ τ₀ ∧ τ₀ ≤ a / vmin := by
  have hle : t - τ₀ ≤ t := (sub_le_self_iff t).mpr hτ
  have hconst_lo : IntervalIntegrable (fun _ : ℝ => vmin) volume (t - τ₀) t :=
    intervalIntegrable_const
  have hconst_hi : IntervalIntegrable (fun _ : ℝ => vmax) volume (t - τ₀) t :=
    intervalIntegrable_const
  have hlo : (∫ s in (t - τ₀)..t, vmin) ≤ ∫ s in (t - τ₀)..t, g s :=
    intervalIntegral.integral_mono_on hle hconst_lo hint (fun x _ => (hb x).1)
  have hhi : (∫ s in (t - τ₀)..t, g s) ≤ ∫ s in (t - τ₀)..t, vmax :=
    intervalIntegral.integral_mono_on hle hint hconst_hi (fun x _ => (hb x).2)
  rw [intervalIntegral.integral_const] at hlo hhi
  have hsub : t - (t - τ₀) = τ₀ := sub_sub_cancel t τ₀
  rw [hsub, smul_eq_mul] at hlo hhi
  rw [← heq] at hlo hhi
  have hvmax : 0 < vmax := lt_of_lt_of_le hvmin (le_trans (hb t).1 (hb t).2)
  exact ⟨(div_le_iff₀ hvmax).mpr hhi, (le_div_iff₀ hvmin).mpr hlo⟩

/-- Constant delay from a threshold integral: if `a` equals the integral of `g` over
`[t - τ₀, t]` and `g s = c` for every `s` with `0 < c`, then `τ₀ = a / c`, since the
integral of the constant function `c` over an interval of length `τ₀` is `τ₀ * c`. -/
private theorem const_delay_of_threshold {a c τ₀ : ℝ} {g : ℝ → ℝ} {t : ℝ}
    (hc : 0 < c) (heq : a = ∫ s in (t - τ₀)..t, g s) (hg : ∀ s : ℝ, g s = c) :
    τ₀ = a / c := by
  have hsub : t - (t - τ₀) = τ₀ := sub_sub_cancel t τ₀
  have heq2 : a = τ₀ * c := by
    simpa only [hg, intervalIntegral.integral_const, hsub, smul_eq_mul] using heq
  rw [eq_div_iff (ne_of_gt hc)]
  exact heq2.symm

/-- **Goodwin operon model with state-dependent transcription and translation delays.**
Let `aM, aI > 0` and `μ ≥ 0`, let the concentrations `M`, `I`, `E` be nonnegative at all real
times, let `f` be a free-operator fraction (`IsFeedback`), let the velocities `vM`, `vI` be
positive at nonnegative arguments, and let the delays `τM`, `τI` be nonnegative for `t ≥ 0` and
meet the transcription and translation thresholds (`HasThresholdDelays`). Then:
* positive lower and upper velocity bounds give the delay bounds
  `aM / vMmax ≤ τM(t) ≤ aM / vMmin` and `aI / vImax ≤ τI(t) ≤ aI / vImin` for every `t ≥ 0`;
* constant positive velocities `cM`, `cI` give the positive constant delays `aM / cM`, `aI / cI`
  and velocity ratios one; with these constant velocities and zero growth `μ = 0`, the operon
  equations (`HasDynamics`) hold exactly when the constant-delay Goodwin equations
  (`HasGoodwinDynamics`) hold;
* the Goodwin equations with zero delays are the instantaneous model with `F = βM f`.

Source: T. Gedeon, A. R. Humphries, M. C. Mackey, H.-O. Walther and Z. Wang,
"Operon dynamics with state dependent transcription and/or translation delays",
J. Math. Biol. 84 (2022), article 2, Sections 2.1–2.5, Equations (2.1)–(2.22), Table 1,
https://doi.org/10.1007/s00285-021-01693-0. -/
public theorem goodwinOperon_model_and_reductions
    (μ βM βI βE γM γI γE aM aI K K₁ n : ℝ)
    (vM vI f M I E τM τI : ℝ → ℝ)
    (hμ : 0 ≤ μ) (haM : 0 < aM) (haI : 0 < aI)
    (hconcentrations : ∀ t : ℝ, 0 ≤ M t ∧ 0 ≤ I t ∧ 0 ≤ E t)
    (hfeedback : IsFeedback f K K₁ n)
    (hvelocities : ∀ x : ℝ, 0 ≤ x → 0 < vM x ∧ 0 < vI x)
    (hcausal : ∀ t : ℝ, 0 ≤ t → 0 ≤ τM t ∧ 0 ≤ τI t)
    (hthresholds : HasThresholdDelays aM aI vM vI M E τM τI) :
    (∀ vMmin vMmax vImin vImax : ℝ,
      0 < vMmin → 0 < vImin →
      (∀ x : ℝ, 0 ≤ x → vMmin ≤ vM x ∧ vM x ≤ vMmax) →
      (∀ x : ℝ, 0 ≤ x → vImin ≤ vI x ∧ vI x ≤ vImax) →
      ∀ t : ℝ, 0 ≤ t →
        aM / vMmax ≤ τM t ∧ τM t ≤ aM / vMmin ∧
        aI / vImax ≤ τI t ∧ τI t ≤ aI / vImin) ∧
    (∀ cM cI : ℝ, 0 < cM → 0 < cI →
      (∀ x : ℝ, 0 ≤ x → vM x = cM) →
      (∀ x : ℝ, 0 ≤ x → vI x = cI) →
      (∀ t : ℝ, 0 ≤ t →
        τM t = aM / cM ∧ τI t = aI / cI ∧ 0 < τM t ∧ 0 < τI t ∧
        vM (E t) / vM (E (t - τM t)) = 1 ∧
        vI (M t) / vI (M (t - τI t)) = 1) ∧
      (μ = 0 →
        (γM + μ = γM ∧ γI + μ = γI ∧ γE + μ = γE) ∧
        (HasDynamics μ βM βI βE γM γI γE vM vI f M I E τM τI ↔
          HasGoodwinDynamics βM βI βE γM γI γE f M I E
            (fun _ => aM / cM) (fun _ => aI / cI)))) ∧
    (HasGoodwinDynamics βM βI βE γM γI γE f M I E (fun _ => 0) (fun _ => 0) ↔
      ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt M ((fun x => βM * f x) (E t) - γM * M t) (Ici t) t ∧
        HasDerivWithinAt I (βI * M t - γI * I t) (Ici t) t ∧
        HasDerivWithinAt E (βE * I t - γE * E t) (Ici t) t) := by
  have _ := hμ
  have _ := hfeedback
  have _ := hvelocities
  refine ⟨?_, ?_, ?_⟩
  · intro vMmin vMmax vImin vImax hvMmin hvImin hbM hbI t ht
    obtain ⟨hτM, hτI⟩ := hcausal t ht
    obtain ⟨hintM, heqM, hintI, heqI⟩ := hthresholds t ht
    have hbM' : ∀ s : ℝ, vMmin ≤ vM (E s) ∧ vM (E s) ≤ vMmax :=
      fun s => hbM (E s) (hconcentrations s).2.2
    have hbI' : ∀ s : ℝ, vImin ≤ vI (M s) ∧ vI (M s) ≤ vImax :=
      fun s => hbI (M s) (hconcentrations s).1
    obtain ⟨hloM, hhiM⟩ := delay_bounds_of_threshold hτM hintM heqM hvMmin hbM'
    obtain ⟨hloI, hhiI⟩ := delay_bounds_of_threshold hτI hintI heqI hvImin hbI'
    exact ⟨hloM, hhiM, hloI, hhiI⟩
  · intro cM cI hcM hcI hvM hvI
    have hEM : ∀ s : ℝ, vM (E s) = cM :=
      fun s => hvM (E s) (hconcentrations s).2.2
    have hIM : ∀ s : ℝ, vI (M s) = cI :=
      fun s => hvI (M s) (hconcentrations s).1
    have hconst : ∀ t : ℝ, 0 ≤ t →
        τM t = aM / cM ∧ τI t = aI / cI ∧ 0 < τM t ∧ 0 < τI t ∧
        vM (E t) / vM (E (t - τM t)) = 1 ∧
        vI (M t) / vI (M (t - τI t)) = 1 := by
      intro t ht
      obtain ⟨_, heqM, _, heqI⟩ := hthresholds t ht
      have hτM : τM t = aM / cM := const_delay_of_threshold hcM heqM hEM
      have hτI : τI t = aI / cI := const_delay_of_threshold hcI heqI hIM
      have hposM : 0 < τM t := by
        rw [hτM]
        exact div_pos haM hcM
      have hposI : 0 < τI t := by
        rw [hτI]
        exact div_pos haI hcI
      have hrM : vM (E t) / vM (E (t - τM t)) = 1 := by
        rw [hvM (E t) (hconcentrations t).2.2,
          hvM (E (t - τM t)) (hconcentrations (t - τM t)).2.2,
          div_self (ne_of_gt hcM)]
      have hrI : vI (M t) / vI (M (t - τI t)) = 1 := by
        rw [hvI (M t) (hconcentrations t).1,
          hvI (M (t - τI t)) (hconcentrations (t - τI t)).1,
          div_self (ne_of_gt hcI)]
      exact ⟨hτM, hτI, hposM, hposI, hrM, hrI⟩
    refine ⟨hconst, fun hμ0 => ⟨⟨by simp [hμ0], by simp [hμ0], by simp [hμ0]⟩, ?_⟩⟩
    constructor
    · intro hdyn t ht
      obtain ⟨hM, hI, hE⟩ := hdyn t ht
      obtain ⟨hτM, hτI, _, _, hrM, hrI⟩ := hconst t ht
      have hvalM : βM * Real.exp (-μ * τM t) * (vM (E t) / vM (E (t - τM t))) *
          f (E (t - τM t)) - (γM + μ) * M t =
          βM * f (E (t - aM / cM)) - γM * M t := by
        rw [hμ0, hrM, hτM]
        simp
      have hvalI : βI * Real.exp (-μ * τI t) * (vI (M t) / vI (M (t - τI t))) *
          M (t - τI t) - (γI + μ) * I t =
          βI * M (t - aI / cI) - γI * I t := by
        rw [hμ0, hrI, hτI]
        simp
      have hvalE : βE * I t - (γE + μ) * E t = βE * I t - γE * E t := by simp [hμ0]
      refine ⟨?_, ?_, ?_⟩
      · simpa only [hvalM] using hM
      · simpa only [hvalI] using hI
      · simpa only [hvalE] using hE
    · intro hgw t ht
      obtain ⟨hM, hI, hE⟩ := hgw t ht
      obtain ⟨hτM, hτI, _, _, hrM, hrI⟩ := hconst t ht
      have hvalM : βM * Real.exp (-μ * τM t) * (vM (E t) / vM (E (t - τM t))) *
          f (E (t - τM t)) - (γM + μ) * M t =
          βM * f (E (t - aM / cM)) - γM * M t := by
        rw [hμ0, hrM, hτM]
        simp
      have hvalI : βI * Real.exp (-μ * τI t) * (vI (M t) / vI (M (t - τI t))) *
          M (t - τI t) - (γI + μ) * I t =
          βI * M (t - aI / cI) - γI * I t := by
        rw [hμ0, hrI, hτI]
        simp
      have hvalE : βE * I t - (γE + μ) * E t = βE * I t - γE * E t := by simp [hμ0]
      refine ⟨?_, ?_, ?_⟩
      · simpa only [← hvalM] using hM
      · simpa only [← hvalI] using hI
      · simpa only [← hvalE] using hE
  · constructor
    · intro hgw t ht
      obtain ⟨hM, hI, hE⟩ := hgw t ht
      refine ⟨?_, ?_, ?_⟩
      · simpa only [sub_zero] using hM
      · simpa only [sub_zero] using hI
      · exact hE
    · intro h t ht
      obtain ⟨hM, hI, hE⟩ := h t ht
      refine ⟨?_, ?_, ?_⟩
      · simpa only [sub_zero] using hM
      · simpa only [sub_zero] using hI
      · exact hE

end WantedExt.Biology.GoodwinOperonWanted
