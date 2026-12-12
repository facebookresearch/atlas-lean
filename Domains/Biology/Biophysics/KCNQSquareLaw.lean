/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Square-law activation of KCNQ channels by PIP2

This module proves `squareLaw_kinetics`: for `Kd > 0`, `c ≥ 0`, `Imax > 0` and
the square law `I(t) / Imax = b(t)^2` with `b(t) = c(t) / (Kd + c(t))`, an assumed
exponential depletion `b(t) = b₀ * Real.exp (-t / τ)` for `t ≥ 0` with `0 < τ` and
`0 ≤ b₀ < 1` gives a current decay with time constant `τ / 2`, and an assumed recovery
`b(t) = 1 - Real.exp (-t / τ)` for `t ≥ 0` with `0 < τ` gives the squared recovery curve,
S-shaped with zero initial slope and an inflection point at `t = τ * Real.log 2`.

It provides `boundFraction`, the fast-equilibrium bound fraction
`b(t) = c(t) / (Kd + c(t))`; `IsInflectionPoint`, which certifies an inflection
point of a function from its first two derivatives; and `squareLaw_kinetics`,
the main theorem: for `Kd > 0`, `c ≥ 0`, `Imax > 0` and the square law
`I(t) / Imax = b(t)^2`, exponential depletion `b(t) = b₀ * Real.exp (-t / τ)` for
`t ≥ 0` with `0 < τ` and `0 ≤ b₀ < 1` yields `I(t) / Imax = b₀ ^ 2 * Real.exp (-2 * t / τ)`
for `t ≥ 0`, while recovery `b(t) = 1 - Real.exp (-t / τ)` for `t ≥ 0` with `0 < τ` yields
`I(t) / Imax = (1 - Real.exp (-t / τ)) ^ 2` for `t ≥ 0`, with
`fun t => I t / Imax` having one-sided derivative `0` at `0` within `[0, ∞)` and the
recovery curve `(1 - Real.exp (-t / τ)) ^ 2` having an inflection point at
`τ * Real.log 2`.

Source: B. H. Falkenburger, J. B. Jensen, B. Hille, "Kinetics of PIP2
metabolism and KCNQ2/3 channel regulation studied with a voltage-sensitive
phosphatase in living cells", Journal of General Physiology 135 (2010),
Results (square law relating current to probe FRET, Fig. 4) and the kinetic
model (KCNQ current `= (KCNQ_PIP_2)^2`),
https://doi.org/10.1085/jgp.200910345 (PMC2812502).
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.KCNQSquareLawWanted

/-- Fast-equilibrium bound fraction `b(t) = c(t) / (Kd + c(t))` of a channel
site with dissociation constant `Kd`, where `c` is the free membrane PIP2
density; the setting is `Kd > 0` and `c ≥ 0` (the formula is read with
`x / 0 = 0` outside it). Binding equilibrates fast compared with changes in `c`.
It is `MathlibExt.Biology.Dynamics.GoldbeterKoshland.hill 1 Kd (c t)`, the Hill function with
exponent `1`. -/
noncomputable def boundFraction (Kd : ℝ) (c : ℝ → ℝ) (t : ℝ) : ℝ :=
  c t / (Kd + c t)

/-- `f` has an inflection point at `a` with first and second derivative
functions `f'` and `f''`: `f` and `f'` are everywhere differentiable with those
derivatives, `f'' a = 0`, and `f''` has a strict sign on the whole of each side
of `a`, opposite on the two sides: `0 < f'' x` for all `x < a` and `f'' x < 0`
for all `x > a`, or the reverse. -/
def IsInflectionPoint (f f' f'' : ℝ → ℝ) (a : ℝ) : Prop :=
  (∀ x, HasDerivAt f (f' x) x) ∧
  (∀ x, HasDerivAt f' (f'' x) x) ∧
  f'' a = 0 ∧
  (((∀ x, x < a → 0 < f'' x) ∧ ∀ x, a < x → f'' x < 0) ∨
    ((∀ x, x < a → f'' x < 0) ∧ ∀ x, a < x → 0 < f'' x))

/-- Derivative of the linear map `t ↦ -t / τ`. -/
private theorem hasDerivAt_neg_div (τ : ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => -t / τ) (-1 / τ) x := by
  simpa using ((hasDerivAt_id' x).neg.div_const τ)

/-- First derivative of the recovery curve `t ↦ (1 - Real.exp (-t / τ)) ^ 2`. -/
private theorem hasDerivAt_recovery (τ : ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (1 - Real.exp (-t / τ)) ^ 2)
      (2 * (1 - Real.exp (-x / τ)) * (Real.exp (-x / τ) / τ)) x := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (-t / τ)) (Real.exp (-x / τ) * (-1 / τ)) x :=
    (hasDerivAt_neg_div τ x).exp
  have hg : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t / τ)) (-(Real.exp (-x / τ) * (-1 / τ))) x :=
    he.const_sub 1
  have hmul : HasDerivAt (fun t : ℝ => (1 - Real.exp (-t / τ)) * (1 - Real.exp (-t / τ)))
      ((-(Real.exp (-x / τ) * (-1 / τ))) * (1 - Real.exp (-x / τ)) +
        (1 - Real.exp (-x / τ)) * (-(Real.exp (-x / τ) * (-1 / τ)))) x :=
    hg.mul hg
  simp only [pow_two]
  convert hmul using 1
  ring

/-- Second derivative of the recovery curve. -/
private theorem hasDerivAt_recovery' (τ : ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * (1 - Real.exp (-t / τ)) * (Real.exp (-t / τ) / τ))
      (2 * Real.exp (-x / τ) * (2 * Real.exp (-x / τ) - 1) / τ ^ 2) x := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (-t / τ)) (Real.exp (-x / τ) * (-1 / τ)) x :=
    (hasDerivAt_neg_div τ x).exp
  have hg : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t / τ)) (-(Real.exp (-x / τ) * (-1 / τ))) x :=
    he.const_sub 1
  have hA : HasDerivAt (fun t : ℝ => 2 * (1 - Real.exp (-t / τ)))
      (2 * (-(Real.exp (-x / τ) * (-1 / τ)))) x :=
    hg.const_mul 2
  have hB : HasDerivAt (fun t : ℝ => Real.exp (-t / τ) / τ)
      ((Real.exp (-x / τ) * (-1 / τ)) / τ) x :=
    he.div_const τ
  have hmul : HasDerivAt (fun t : ℝ => (2 * (1 - Real.exp (-t / τ))) * (Real.exp (-t / τ) / τ))
      ((2 * (-(Real.exp (-x / τ) * (-1 / τ)))) * (Real.exp (-x / τ) / τ) +
        (2 * (1 - Real.exp (-x / τ))) * ((Real.exp (-x / τ) * (-1 / τ)) / τ)) x :=
    hA.mul hB
  convert hmul using 1
  ring

/-- `Real.exp (-Real.log 2) = 1 / 2`. -/
private theorem exp_neg_log_two : Real.exp (-Real.log 2) = 1 / 2 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num

/-- At `t = τ * Real.log 2` the exponential is `1 / 2`. -/
private theorem exp_inflection (τ : ℝ) (hτ : 0 < τ) :
    Real.exp (-(τ * Real.log 2) / τ) = 1 / 2 := by
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  have harg : (-(τ * Real.log 2) / τ) = -Real.log 2 := by
    rw [neg_div, neg_inj, mul_div_cancel_left₀ (Real.log 2) hτ0]
  rw [harg]
  exact exp_neg_log_two

/-- Left of `τ * Real.log 2` the exponential exceeds `1 / 2`. -/
private theorem half_lt_exp_left (τ : ℝ) (hτ : 0 < τ) (x : ℝ) (h : x < τ * Real.log 2) :
    1 / 2 < Real.exp (-x / τ) := by
  have h1 : x / τ < Real.log 2 := by
    rw [div_lt_iff₀ hτ, mul_comm (Real.log 2) τ]
    exact h
  have h2 : -Real.log 2 < -x / τ := by
    rw [neg_div]
    exact neg_lt_neg h1
  rw [← exp_neg_log_two]
  exact Real.exp_strictMono h2

/-- Right of `τ * Real.log 2` the exponential is below `1 / 2`. -/
private theorem exp_lt_half_right (τ : ℝ) (hτ : 0 < τ) (x : ℝ) (h : τ * Real.log 2 < x) :
    Real.exp (-x / τ) < 1 / 2 := by
  have h1 : Real.log 2 < x / τ := by
    rw [lt_div_iff₀ hτ, mul_comm (Real.log 2) τ]
    exact h
  have h2 : -x / τ < -Real.log 2 := by
    rw [neg_div]
    exact neg_lt_neg h1
  rw [← exp_neg_log_two]
  exact Real.exp_strictMono h2

/-- The second derivative of the recovery curve vanishes at `τ * Real.log 2`. -/
private theorem secondDeriv_inflection (τ : ℝ) (hτ : 0 < τ) :
    2 * Real.exp (-(τ * Real.log 2) / τ) * (2 * Real.exp (-(τ * Real.log 2) / τ) - 1) / τ ^ 2
      = 0 := by
  rw [exp_inflection τ hτ]
  ring

/-- The second derivative of the recovery curve is positive left of `τ * Real.log 2`. -/
private theorem secondDeriv_pos (τ : ℝ) (hτ : 0 < τ) (x : ℝ) (h : x < τ * Real.log 2) :
    0 < 2 * Real.exp (-x / τ) * (2 * Real.exp (-x / τ) - 1) / τ ^ 2 := by
  have hhalf := half_lt_exp_left τ hτ x h
  have hepos : 0 < Real.exp (-x / τ) := Real.exp_pos _
  have hτ2 : 0 < τ ^ 2 := by positivity
  have hsub : 0 < 2 * Real.exp (-x / τ) - 1 := by linarith
  exact div_pos (mul_pos (by linarith) hsub) hτ2

/-- The second derivative of the recovery curve is negative right of `τ * Real.log 2`. -/
private theorem secondDeriv_neg (τ : ℝ) (hτ : 0 < τ) (x : ℝ) (h : τ * Real.log 2 < x) :
    2 * Real.exp (-x / τ) * (2 * Real.exp (-x / τ) - 1) / τ ^ 2 < 0 := by
  have hhalf := exp_lt_half_right τ hτ x h
  have hepos : 0 < Real.exp (-x / τ) := Real.exp_pos _
  have hτ2 : 0 < τ ^ 2 := by positivity
  have hsub : 2 * Real.exp (-x / τ) - 1 < 0 := by linarith
  have hnum : 2 * Real.exp (-x / τ) * (2 * Real.exp (-x / τ) - 1) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) hsub
  exact div_neg_of_neg_of_pos hnum hτ2

set_option linter.unusedVariables false in
/-- **Square-law activation of KCNQ channels by PIP2** (Falkenburger–Jensen–Hille
2010): with `Kd > 0`, a nonnegative free PIP2 density `c`, a positive maximal
current `Imax`, and the square law `I(t) / Imax = b(t)^2` where
`b(t) = c(t) / (Kd + c(t))`, exponential depletion `b(t) = b₀ e^{-t/τ}` for
`t ≥ 0` gives `I(t) / Imax = b₀^2 e^{-2t/τ}` there (decay with time constant
`τ/2`), while recovery `b(t) = 1 - e^{-t/τ}` for `t ≥ 0` gives
`I(t) / Imax = (1 - e^{-t/τ})^2`, with zero initial slope (one-sided derivative
at `0`) and with the recovery curve `(1 - e^{-t/τ})^2` having an inflection
point at `t = τ ln 2`. Time is measured from the start of depletion or
recovery. The hypotheses `0 < Imax` (positive current scale), `0 ≤ c`
(density), `0 ≤ b₀ < 1` (admissible initial bound fraction) and `0 < τ` supply
the source's standard conditions. The source states the square law, the time
constant `τ/2` and the squared recovery `1 - 2e^{-t/τ} + e^{-2t/τ}`, which it
calls S-shaped; the zero initial slope and the inflection point at `τ ln 2`
follow from that formula by one-line calculus.

Source: B. H. Falkenburger, J. B. Jensen, B. Hille, "Kinetics of PIP2
metabolism and KCNQ2/3 channel regulation studied with a voltage-sensitive
phosphatase in living cells", Journal of General Physiology 135 (2010),
https://doi.org/10.1085/jgp.200910345 (PMC2812502). -/
public theorem squareLaw_kinetics (Kd : ℝ) (hKd : 0 < Kd)
    (c I : ℝ → ℝ) (Imax : ℝ) (hImax : 0 < Imax)
    (hc : ∀ t, 0 ≤ c t)
    (hsq : ∀ t, I t / Imax = (boundFraction Kd c t) ^ 2) :
    (∀ (b₀ τ : ℝ), 0 < τ → 0 ≤ b₀ → b₀ < 1 →
      (∀ t, 0 ≤ t → boundFraction Kd c t = b₀ * Real.exp (-t / τ)) →
      ∀ t, 0 ≤ t → I t / Imax = b₀ ^ 2 * Real.exp (-2 * t / τ)) ∧
    ∀ (τ : ℝ), 0 < τ →
      (∀ t, 0 ≤ t → boundFraction Kd c t = 1 - Real.exp (-t / τ)) →
      (∀ t, 0 ≤ t → I t / Imax = (1 - Real.exp (-t / τ)) ^ 2) ∧
      HasDerivWithinAt (fun t => I t / Imax) 0 (Set.Ici 0) 0 ∧
      ∃ f' f'' : ℝ → ℝ,
        IsInflectionPoint (fun t => (1 - Real.exp (-t / τ)) ^ 2) f' f''
          (τ * Real.log 2) := by
  constructor
  · intro b₀ τ hτ _ _ hb t ht
    rw [hsq t, hb t ht, mul_pow]
    congr 1
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  · intro τ hτ hr
    have hI : ∀ t, 0 ≤ t → I t / Imax = (1 - Real.exp (-t / τ)) ^ 2 := fun t ht => by
      rw [hsq t, hr t ht]
    refine ⟨hI, ?_, ?_⟩
    · have h0 : HasDerivAt (fun t : ℝ => (1 - Real.exp (-t / τ)) ^ 2) 0 0 := by
        have h := hasDerivAt_recovery τ 0
        simpa using h
      refine h0.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hI 0 le_rfl)
      refine Filter.eventuallyEq_of_mem self_mem_nhdsWithin ?_
      intro x hx
      exact hI x (Set.mem_Ici.mp hx)
    · exact ⟨fun t => 2 * (1 - Real.exp (-t / τ)) * (Real.exp (-t / τ) / τ),
        fun t => 2 * Real.exp (-t / τ) * (2 * Real.exp (-t / τ) - 1) / τ ^ 2,
        fun x => hasDerivAt_recovery τ x, fun x => hasDerivAt_recovery' τ x,
        secondDeriv_inflection τ hτ,
        Or.inl ⟨fun x hx => secondDeriv_pos τ hτ x hx, fun x hx => secondDeriv_neg τ hτ x hx⟩⟩

end WantedExt.Biology.Biophysics.KCNQSquareLawWanted
