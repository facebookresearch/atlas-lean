/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Order.Filter.AtTopBot.Floor

/-!
# Linear impulsive equations with periodic pulses

A scalar function `x` is *pulsed* with fraction `θ` and period `τ` (`IsPulsed`) when it is
left-continuous at the pulse times `kτ`, `k ≥ 1`, and jumps to `(1 - θ) x(kτ)` right after every
pulse time `kτ`, `k ≥ 0`. For `b > 0`, `τ > 0` and `0 ≤ θ ≤ 1`, the linear impulsive equation

  `u'(t) = a - b u(t)` for `t ≠ kτ`, `u(kτ⁺) = (1 - θ) u(kτ)`,

has the explicit periodic solution (`periodicSolution`)

  `ũ(t) = a / b + (u* - a / b) e^{-b (t - kτ)}` for `kτ < t ≤ (k + 1) τ`,
  `u* = (a / b) (1 - θ) (1 - e^{-bτ}) / (1 - (1 - θ) e^{-bτ})`,

where `u*` (`fixedPoint`) solves `u* = (1 - θ) (a / b + (u* - a / b) e^{-bτ})`, the
fixed-point equation of the stroboscopic map sampled right after the pulses
(`fixedPoint_eq_stroboscopic`). The periodic solution
attracts every solution exponentially (`abs_sub_periodicSolution_le`), so it is the only
`τ`-periodic solution (`eq_periodicSolution_of_periodic`). For `a ≥ 0` its largest value, taken
just before each pulse, is `(a / b) (1 - e^{-bτ}) / (1 - (1 - θ) e^{-bτ})` (`periodicMax`).

Differential inequalities compare with the periodic solution in the same way: a pulsed `x` with
`x' ≤ a - b x` between the pulses from the pulse time `k₀τ` on satisfies
`x(t) - ũ(t) ≤ max (x(k₀τ) - ũ(k₀τ)) 0 · e^{-b (t - k₀τ)}` (`sub_periodicSolution_le`), and
symmetrically for `x' ≥ a - b x` (`periodicSolution_sub_le`). Both follow from
`le_max_mul_exp_of_pulses`: the positive part of a function `g` with `g' ≤ -b g` between the
pulses decays like `e^{-bt}` as long as no jump raises it.

## Main definitions

* `IsPulsed`, `IsSolution`: pulsed functions and solutions of the linear impulsive equation.
* `fixedPoint`, `periodicSolution`, `periodicMax`.

## Main results

* `isSolution_periodicSolution`, `periodicSolution_add_period`, `periodicSolution_pos`:
  the periodic solution is a `τ`-periodic solution, positive when `a > 0` and `θ < 1`.
* `fixedPoint_eq_stroboscopic`, `one_sub_mul_periodicMax`: `u*` is a fixed point of the
  stroboscopic map, and the pulse maps `periodicMax` to `u*`.
* `periodicSolution_mul_period`, `fixedPoint_le_periodicSolution`,
  `periodicSolution_le_periodicMax`, `periodicMax_le`: for `a ≥ 0` its range lies between `u*` and
  its value at the pulse times, `periodicMax`, which is at most `a / b`.
* `periodicSolution_const_mul`: it is linear in the input rate `a`.
* `abs_sub_periodicSolution_le`, `tendsto_sub_periodicSolution`: every solution approaches it
  exponentially.
* `eq_periodicSolution_of_periodic`: it is the only `τ`-periodic solution.
* `le_max_mul_exp_of_pulses`, `sub_periodicSolution_le`, `periodicSolution_sub_le`: comparison
  with differential inequalities between the pulses.

## References

* S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with pulse
  vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007 (2007),
  64870, Section 2, Lemma 1 and its proof (Eqs. (15)–(19)), doi:10.1155/2007/64870.
-/

@[expose] public section

open Real Set Filter Topology

namespace MathlibExt.Analysis.ODE.ImpulsiveLinear

/-- **Pulsed function.** `x` is left-continuous at the pulse times `(k + 1) τ` and jumps to
`(1 - θ) x(kτ)` right after every pulse time `kτ`, `k ≥ 0`: its right limit at `kτ` is
`(1 - θ) x(kτ)`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 2, Eq. (15). -/
structure IsPulsed (θ τ : ℝ) (x : ℝ → ℝ) : Prop where
  /-- Left continuity at the pulse times `(k + 1) τ`. -/
  left : ∀ k : ℕ, ContinuousWithinAt x (Iic ((k + 1) * τ)) ((k + 1) * τ)
  /-- The right limit at the pulse time `kτ` is `(1 - θ) x(kτ)`. -/
  jump : ∀ k : ℕ, Tendsto x (𝓝[>] (k * τ)) (𝓝 ((1 - θ) * x (k * τ)))

/-- **Solution of the linear impulsive equation.** `u` is pulsed (`IsPulsed θ τ u`) and solves
`u' = a - b u` on every open interval `(kτ, (k + 1) τ)` between consecutive pulse times.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 2, Eq. (15). -/
structure IsSolution (a b θ τ : ℝ) (u : ℝ → ℝ) : Prop where
  /-- The pulses. -/
  pulsed : IsPulsed θ τ u
  /-- The equation between the pulses. -/
  hasDerivAt : ∀ k : ℕ, ∀ t ∈ Ioo (k * τ) ((k + 1) * τ), HasDerivAt u (a - b * u t) t

/-- **Post-pulse value of the periodic solution.**
`u* = (a / b) (1 - θ) (1 - e^{-bτ}) / (1 - (1 - θ) e^{-bτ})`; for `b > 0`, `τ > 0` and `0 ≤ θ` it
solves the fixed-point equation `u* = (1 - θ) (a / b + (u* - a / b) e^{-bτ})` of the stroboscopic
map (`fixedPoint_eq_stroboscopic`).

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 2, Lemma 1 and Eq. (18). -/
noncomputable def fixedPoint (a b θ τ : ℝ) : ℝ :=
  a / b * ((1 - θ) * (1 - exp (-b * τ)) / (1 - (1 - θ) * exp (-b * τ)))

/-- **Periodic solution of the linear impulsive equation.**
`ũ(t) = a / b + (u* - a / b) e^{-b (t - kτ)}` for `kτ < t ≤ (k + 1) τ`, where `k = ⌈t / τ⌉ - 1`
and `u* = fixedPoint a b θ τ`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 2, Lemma 1, Eq. (16). -/
noncomputable def periodicSolution (a b θ τ t : ℝ) : ℝ :=
  a / b + (fixedPoint a b θ τ - a / b) * exp (-b * (t - (⌈t / τ⌉ - 1) * τ))

/-- **Value of the periodic solution at the pulse times.**
`(a / b) (1 - e^{-bτ}) / (1 - (1 - θ) e^{-bτ})`. For `b > 0`, `τ > 0` and `0 ≤ θ`, it is the value
of the periodic solution at the pulse times (`periodicSolution_mul_period`) and, for `a ≥ 0`, its
largest value (`periodicSolution_le_periodicMax`).

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 2, Lemma 1 (the value of Eq. (16) at `t = (k + 1) τ`). -/
noncomputable def periodicMax (a b θ τ : ℝ) : ℝ :=
  a / b * ((1 - exp (-b * τ)) / (1 - (1 - θ) * exp (-b * τ)))

variable {a b θ τ : ℝ}

private theorem denom_pos (hb : 0 < b) (hτ : 0 < τ) (hθ0 : 0 ≤ θ) :
    0 < 1 - (1 - θ) * exp (-b * τ) := by
  have he : exp (-b * τ) < 1 := exp_lt_one_iff.mpr (by nlinarith)
  have : (1 - θ) * exp (-b * τ) < 1 := by
    calc (1 - θ) * exp (-b * τ) ≤ 1 * exp (-b * τ) :=
          mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
      _ < 1 := by rw [one_mul]; exact he
  linarith

private theorem ceil_eq_of_mem_Ioc (hτ : 0 < τ) {k : ℤ} {t : ℝ}
    (ht : t ∈ Ioc (k * τ) ((k + 1) * τ)) : ⌈t / τ⌉ = k + 1 := by
  rw [Int.ceil_eq_iff]
  push_cast
  constructor
  · rw [lt_div_iff₀ hτ]; linarith [ht.1]
  · rw [div_le_iff₀ hτ]; exact ht.2

/-- **The periodic solution on one period.** For `kτ < t ≤ (k + 1) τ`,
`ũ(t) = a / b + (u* - a / b) e^{-b (t - kτ)}`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 2, Lemma 1, Eq. (16). -/
theorem periodicSolution_eq (hτ : 0 < τ) {k : ℤ} {t : ℝ} (ht : t ∈ Ioc (k * τ) ((k + 1) * τ)) :
    periodicSolution a b θ τ t =
      a / b + (fixedPoint a b θ τ - a / b) * exp (-b * (t - k * τ)) := by
  rw [periodicSolution, ceil_eq_of_mem_Ioc hτ ht]
  push_cast
  ring_nf

/-- **Periodicity.** `ũ(t + τ) = ũ(t)`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 2, Lemma 1. -/
theorem periodicSolution_add_period (hτ : 0 < τ) (t : ℝ) :
    periodicSolution a b θ τ (t + τ) = periodicSolution a b θ τ t := by
  have h : (t + τ) / τ = t / τ + 1 := by field_simp
  rw [periodicSolution, periodicSolution, h, Int.ceil_add_one]
  push_cast
  ring_nf

/-- **Periodicity over `n` periods.** For `τ > 0`, `ũ(t + nτ) = ũ(t)` for every `n : ℕ`. -/
theorem periodicSolution_add_nat_mul (hτ : 0 < τ) (t : ℝ) (n : ℕ) :
    periodicSolution a b θ τ (t + n * τ) = periodicSolution a b θ τ t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show t + ((n + 1 : ℕ) : ℝ) * τ = (t + n * τ) + τ by push_cast; ring,
      periodicSolution_add_period hτ, ih]

private theorem periodicMax_eq_add (hb : 0 < b) (hτ : 0 < τ) (hθ0 : 0 ≤ θ) :
    periodicMax a b θ τ = a / b + (fixedPoint a b θ τ - a / b) * exp (-b * τ) := by
  have hD := denom_pos hb hτ hθ0
  rw [fixedPoint, periodicMax]
  generalize exp (-b * τ) = E at *
  generalize hDd : 1 - (1 - θ) * E = D at *
  field_simp
  rw [← hDd]
  ring

/-- **Value at the pulse times.** For `b > 0`, `τ > 0` and `0 ≤ θ`, `ũ(kτ) = periodicMax a b θ τ`
for every integer `k`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 2, Lemma 1 (Eq. (16) at `t = kτ`). -/
theorem periodicSolution_mul_period (hb : 0 < b) (hτ : 0 < τ) (hθ0 : 0 ≤ θ) (k : ℤ)
    : periodicSolution a b θ τ (k * τ) = periodicMax a b θ τ := by
  have hD := denom_pos hb hτ hθ0
  rw [periodicSolution_eq (k := k - 1) hτ ⟨by push_cast; nlinarith, by push_cast; linarith⟩]
  have : -b * (k * τ - ((k - 1 : ℤ) : ℝ) * τ) = -b * τ := by push_cast; ring
  rw [this, periodicMax_eq_add hb hτ hθ0]

/-- **The jump of the periodic solution.** `(1 - θ) · periodicMax = u*`: the pulse maps the
value at a pulse time to the post-pulse value.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 2, Lemma 1 and Eq. (18). -/
theorem one_sub_mul_periodicMax : (1 - θ) * periodicMax a b θ τ = fixedPoint a b θ τ := by
  rw [periodicMax, fixedPoint]; ring

/-- **Fixed-point equation of the stroboscopic map.** For `b > 0`, `τ > 0` and `0 ≤ θ`,
`(1 - θ) (a / b + (u* - a / b) e^{-bτ}) = u*`: one period of `u' = a - b u` followed by a pulse
maps the post-pulse value `u*` to itself.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 2, proof of Lemma 1, Eq. (18). -/
theorem fixedPoint_eq_stroboscopic (hb : 0 < b) (hτ : 0 < τ) (hθ0 : 0 ≤ θ) :
    (1 - θ) * (a / b + (fixedPoint a b θ τ - a / b) * exp (-b * τ)) = fixedPoint a b θ τ := by
  rw [← periodicMax_eq_add hb hτ hθ0, one_sub_mul_periodicMax]

private theorem fixedPoint_sub (hb : 0 < b) (hτ : 0 < τ) (hθ0 : 0 ≤ θ) :
    fixedPoint a b θ τ - a / b = -(a / b) * (θ / (1 - (1 - θ) * exp (-b * τ))) := by
  have hD := denom_pos hb hτ hθ0
  rw [fixedPoint]
  generalize exp (-b * τ) = E at *
  generalize hDd : 1 - (1 - θ) * E = D at *
  field_simp
  rw [← hDd]
  ring

/-- **Lower bound.** `u* ≤ ũ(t)` when `a ≥ 0`, `b > 0`, `τ > 0` and `0 ≤ θ`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 2, Lemma 1, Eq. (16). -/
theorem fixedPoint_le_periodicSolution (ha : 0 ≤ a) (hb : 0 < b) (hτ : 0 < τ) (hθ0 : 0 ≤ θ)
    (t : ℝ) : fixedPoint a b θ τ ≤ periodicSolution a b θ τ t := by
  have hD := denom_pos hb hτ hθ0
  have hc : fixedPoint a b θ τ - a / b ≤ 0 := by
    rw [fixedPoint_sub hb hτ hθ0]
    have : 0 ≤ a / b * (θ / (1 - (1 - θ) * exp (-b * τ))) := by positivity
    linarith
  rw [periodicSolution]
  have hs : 0 ≤ t - (⌈t / τ⌉ - 1) * τ := by
    have := Int.ceil_lt_add_one (t / τ)
    have h2 : ((⌈t / τ⌉ : ℝ) - 1) * τ < t := by
      have := mul_lt_mul_of_pos_right (show (⌈t / τ⌉ : ℝ) - 1 < t / τ by linarith) hτ
      rwa [div_mul_cancel₀ _ hτ.ne'] at this
    linarith
  have he : exp (-b * (t - (⌈t / τ⌉ - 1) * τ)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  nlinarith [exp_pos (-b * (t - (⌈t / τ⌉ - 1) * τ))]

/-- **Upper bound.** `ũ(t) ≤ periodicMax a b θ τ` when `a ≥ 0`, `b > 0`, `τ > 0` and `0 ≤ θ`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 2, Lemma 1, Eq. (16). -/
theorem periodicSolution_le_periodicMax (ha : 0 ≤ a) (hb : 0 < b) (hτ : 0 < τ) (hθ0 : 0 ≤ θ)
    (t : ℝ) : periodicSolution a b θ τ t ≤ periodicMax a b θ τ := by
  have hD := denom_pos hb hτ hθ0
  have hc : fixedPoint a b θ τ - a / b ≤ 0 := by
    rw [fixedPoint_sub hb hτ hθ0]
    have : 0 ≤ a / b * (θ / (1 - (1 - θ) * exp (-b * τ))) := by positivity
    linarith
  set k : ℤ := ⌈t / τ⌉ - 1 with hkdef
  have hk : t ∈ Ioc (k * τ) ((k + 1) * τ) := by
    rw [hkdef]
    push_cast
    constructor
    · have := mul_lt_mul_of_pos_right
        (show (⌈t / τ⌉ : ℝ) - 1 < t / τ by linarith [Int.ceil_lt_add_one (t / τ)]) hτ
      rwa [div_mul_cancel₀ _ hτ.ne'] at this
    · have := mul_le_mul_of_nonneg_right (Int.le_ceil (t / τ)) hτ.le
      rw [div_mul_cancel₀ _ hτ.ne'] at this
      linarith
  rw [periodicSolution_eq hτ hk, periodicMax_eq_add hb hτ hθ0]
  have h1 : -b * τ ≤ -b * (t - k * τ) := by nlinarith [hk.2]
  have := exp_le_exp.mpr h1
  nlinarith

/-- **Linearity in the input rate.** `ũ` scales with `a`: the periodic solution for the input
`c a` is `c` times the periodic solution for the input `a`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Appendix, proof of Theorem 1 (the periodic solution (A.8) of (A.7)). -/
theorem periodicSolution_const_mul (c a b θ τ t : ℝ) :
    periodicSolution (c * a) b θ τ t = c * periodicSolution a b θ τ t := by
  simp only [periodicSolution, fixedPoint]; ring

/-- **The largest value is at most the equilibrium.** `periodicMax a b θ τ ≤ a / b` when `a ≥ 0`,
`b > 0`, `τ > 0` and `0 ≤ θ`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 2, Lemma 1. -/
theorem periodicMax_le (ha : 0 ≤ a) (hb : 0 < b) (hτ : 0 < τ) (hθ0 : 0 ≤ θ) :
    periodicMax a b θ τ ≤ a / b := by
  have hD := denom_pos hb hτ hθ0
  have he := (exp_pos (-b * τ)).le
  rw [periodicMax]
  have h1 : (1 - exp (-b * τ)) / (1 - (1 - θ) * exp (-b * τ)) ≤ 1 := by
    rw [div_le_one hD]; nlinarith
  calc a / b * ((1 - exp (-b * τ)) / (1 - (1 - θ) * exp (-b * τ))) ≤ a / b * 1 :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg ha hb.le)
    _ = a / b := mul_one _

/-- **Positivity.** `0 < ũ(t)` when `a, b > 0`, `τ > 0` and `0 ≤ θ < 1`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 2, Lemma 1. -/
theorem periodicSolution_pos (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (t : ℝ) : 0 < periodicSolution a b θ τ t := by
  have hD := denom_pos hb hτ hθ0
  refine lt_of_lt_of_le ?_ (fixedPoint_le_periodicSolution ha.le hb hτ hθ0 t)
  have he : exp (-b * τ) < 1 := exp_lt_one_iff.mpr (by nlinarith)
  rw [fixedPoint]
  have : 0 < 1 - exp (-b * τ) := by linarith
  have : 0 < 1 - θ := by linarith
  positivity

private theorem piece_formula_hasDerivAt (k : ℤ) (t : ℝ) :
    HasDerivAt (fun s => a / b + (fixedPoint a b θ τ - a / b) * exp (-b * (s - k * τ)))
      ((fixedPoint a b θ τ - a / b) * (exp (-b * (t - k * τ)) * (-b * 1))) t :=
  (((((hasDerivAt_id t).sub_const (k * τ)).const_mul (-b)).exp).const_mul _).const_add _

/-- **The periodic solution solves the impulsive equation.** For `b > 0`, `τ > 0` and `0 ≤ θ`, `ũ`
is a solution of the linear impulsive equation.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 2, Lemma 1 and its proof (Eqs. (17)–(19)). -/
theorem isSolution_periodicSolution (hb : 0 < b) (hτ : 0 < τ) (hθ0 : 0 ≤ θ) :
    IsSolution a b θ τ (periodicSolution a b θ τ) := by
  set F : ℤ → ℝ → ℝ := fun k s => a / b + (fixedPoint a b θ τ - a / b) * exp (-b * (s - k * τ))
  have hF : ∀ k : ℤ, Continuous (F k) := fun k => by fun_prop
  have heq : ∀ k : ℤ, ∀ t ∈ Ioc (k * τ) ((k + 1) * τ), periodicSolution a b θ τ t = F k t :=
    fun k t ht => periodicSolution_eq hτ ht
  refine ⟨⟨fun k => ?_, fun k => ?_⟩, fun k t ht => ?_⟩
  · have hmem : ((k + 1 : ℕ) : ℝ) * τ ∈ Ioc ((k : ℤ) * τ) (((k : ℤ) + 1) * τ) := by
      push_cast; constructor <;> nlinarith
    refine ((hF k).continuousWithinAt).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ioc_mem_nhdsLE (show ((k : ℤ) : ℝ) * τ < (k + 1) * τ by
        push_cast; nlinarith)] with s hs
      exact heq k s (by push_cast at hs ⊢; exact hs)
    · exact heq k _ (by push_cast at hmem ⊢; exact hmem)
  · have hval : (1 - θ) * periodicSolution a b θ τ (k * τ) = F k (k * τ) := by
      rw [show ((k : ℕ) : ℝ) * τ = ((k : ℤ) : ℝ) * τ by push_cast; rfl,
        periodicSolution_mul_period hb hτ hθ0, one_sub_mul_periodicMax]
      simp [F]
    rw [hval]
    refine Tendsto.congr' ?_ (((hF k).tendsto _).mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT (show ((k : ℕ) : ℝ) * τ < (k + 1) * τ by nlinarith)]
      with s hs
    exact (heq k s (by push_cast; exact ⟨hs.1, hs.2.le⟩)).symm
  · have h := piece_formula_hasDerivAt (a := a) (b := b) (θ := θ) (τ := τ) (k : ℤ) t
    have hev : periodicSolution a b θ τ =ᶠ[𝓝 t] F k := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact heq k s (by push_cast; exact ⟨hs.1, hs.2.le⟩)
    refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [heq k t (by push_cast; exact ⟨ht.1, ht.2.le⟩)]
    simp only [F]
    field_simp
    ring

-- A point after a pulse time lies in one of the period intervals `(kτ, (k + 1) τ]`.
private theorem exists_mem_Ioc (hτ : 0 < τ) {t : ℝ} (ht : 0 < t) :
    ∃ k : ℕ, t ∈ Ioc (k * τ) ((k + 1) * τ) := by
  have hpos : 0 < t / τ := div_pos ht hτ
  have hn : 1 ≤ ⌈t / τ⌉₊ := Nat.one_le_iff_ne_zero.mpr (by simp [Nat.ceil_eq_zero]; linarith)
  have h1 := Nat.le_ceil (t / τ)
  have h2 := Nat.ceil_lt_add_one hpos.le
  refine ⟨⌈t / τ⌉₊ - 1, ?_, ?_⟩
  · rw [Nat.cast_sub hn]; push_cast
    have := mul_lt_mul_of_pos_right (show (⌈t / τ⌉₊ : ℝ) - 1 < t / τ by linarith) hτ
    rwa [div_mul_cancel₀ _ hτ.ne'] at this
  · rw [Nat.cast_sub hn]; push_cast
    have := mul_le_mul_of_nonneg_right h1 hτ.le
    rw [div_mul_cancel₀ _ hτ.ne'] at this
    linarith

-- On one period, a function with nonpositive derivative stays below its right limit at the
-- left end.
private theorem le_of_piece {h h' : ℝ → ℝ} {p q L : ℝ} (hpq : p < q)
    (hd : ∀ t ∈ Ioo p q, HasDerivAt h (h' t) t) (hn : ∀ t ∈ Ioo p q, h' t ≤ 0)
    (hleft : ContinuousWithinAt h (Iic q) q) (hlim : Tendsto h (𝓝[>] p) (𝓝 L)) :
    ∀ t ∈ Ioc p q, h t ≤ L := by
  have hanti : AntitoneOn h (Ioc p q) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc p q)
    · intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | htq
      · exact hleft.mono Ioc_subset_Iic_self
      · exact (hd t ⟨ht.1, htq⟩).continuousAt.continuousWithinAt
    · rw [interior_Ioc]; intro t ht; exact (hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]; intro t ht; rw [(hd t ht).deriv]; exact hn t ht
  intro t ht
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
  exact hanti ⟨hs.1, hs.2.le.trans ht.2⟩ ht hs.2.le

/-- **Decay of the positive part across pulses.** For `τ > 0`, let `g' ≤ -b g` on every period
interval `(kτ, (k + 1) τ)` with `k ≥ k₀`, let `g` be left-continuous at the pulse times `(k + 1) τ`,
and let its right limit `r k` at each pulse time `kτ`, `k ≥ k₀`, be at most `max (g(kτ)) 0`. Then
`g(t) ≤ max (g(k₀τ)) 0 · e^{-b (t - k₀τ)}` for `t ≥ k₀τ`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Appendix (the comparison theorem for impulsive differential equations used in
the proofs of Theorems 1–3). -/
theorem le_max_mul_exp_of_pulses {g g' : ℝ → ℝ} {r : ℕ → ℝ} {b τ : ℝ} (hτ : 0 < τ) (k₀ : ℕ)
    (hd : ∀ k : ℕ, k₀ ≤ k → ∀ t ∈ Ioo (k * τ) ((k + 1) * τ), HasDerivAt g (g' t) t)
    (hle : ∀ k : ℕ, k₀ ≤ k → ∀ t ∈ Ioo (k * τ) ((k + 1) * τ), g' t ≤ -b * g t)
    (hleft : ∀ k : ℕ, k₀ ≤ k → ContinuousWithinAt g (Iic ((k + 1) * τ)) ((k + 1) * τ))
    (hjump : ∀ k : ℕ, k₀ ≤ k → Tendsto g (𝓝[>] (k * τ)) (𝓝 (r k)))
    (hr : ∀ k : ℕ, k₀ ≤ k → r k ≤ max (g (k * τ)) 0) :
    ∀ t, k₀ * τ ≤ t → g t ≤ max (g (k₀ * τ)) 0 * exp (-b * (t - k₀ * τ)) := by
  set G : ℝ → ℝ := fun t => max (g t) 0 * exp (b * t) with hG
  -- on each period, `G` stays below its value at the left pulse time
  have hpiece : ∀ k : ℕ, k₀ ≤ k → ∀ t ∈ Ioc (k * τ) ((k + 1) * τ), G t ≤ G (k * τ) := by
    intro k hk t ht
    have hlt : (k : ℝ) * τ < (k + 1) * τ := by nlinarith
    have h1 : g t * exp (b * t) ≤ r k * exp (b * (k * τ)) := by
      refine le_of_piece (h := fun s => g s * exp (b * s))
        (h' := fun s => (g' s + b * g s) * exp (b * s)) hlt (fun s hs => ?_) (fun s hs => ?_)
        ?_ ?_ t ht
      · have := (hd k hk s hs).mul (((hasDerivAt_id s).const_mul b).exp)
        refine this.congr_deriv ?_
        simp only [id]; ring
      · have := hle k hk s hs
        have : g' s + b * g s ≤ 0 := by linarith
        exact mul_nonpos_of_nonpos_of_nonneg this (exp_pos _).le
      · exact (hleft k hk).mul (by fun_prop : Continuous fun s => exp (b * s)).continuousWithinAt
      · exact (hjump k hk).mul
          (((by fun_prop : Continuous fun s => exp (b * s)).tendsto _).mono_left
            nhdsWithin_le_nhds)
    have h2 : r k * exp (b * (k * τ)) ≤ max (g (k * τ)) 0 * exp (b * (k * τ)) :=
      mul_le_mul_of_nonneg_right (hr k hk) (exp_pos _).le
    simp only [hG]
    rcases le_total (g t) 0 with hneg | hpos
    · rw [max_eq_right hneg, zero_mul]; positivity
    · rw [max_eq_left hpos]; linarith
  have hind : ∀ n : ℕ, G ((k₀ + n : ℕ) * τ) ≤ G (k₀ * τ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hm : (((k₀ + (n + 1) : ℕ) : ℝ) * τ) ∈ Ioc (((k₀ + n : ℕ) : ℝ) * τ)
          ((((k₀ + n : ℕ) : ℝ) + 1) * τ) := by
        push_cast; constructor <;> nlinarith
      have := hpiece (k₀ + n) (by omega) _ hm
      exact this.trans ih
  intro t ht
  have hGt : G t ≤ G (k₀ * τ) := by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact le_rfl
    · have ht0 : 0 < t := lt_of_le_of_lt (by positivity) hlt
      obtain ⟨k, hk⟩ := exists_mem_Ioc hτ ht0
      have hkk : k₀ ≤ k := by
        have : (k₀ : ℝ) * τ < (k + 1) * τ := hlt.trans_le hk.2
        have : (k₀ : ℝ) < k + 1 := lt_of_mul_lt_mul_right this hτ.le
        exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
      have h1 := hpiece k hkk t hk
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkk
      exact h1.trans (hind n)
  have hexp : exp (-b * (t - k₀ * τ)) = exp (b * (k₀ * τ)) / exp (b * t) := by
    rw [← exp_sub]; ring_nf
  rw [hexp, mul_div_assoc', le_div_iff₀ (exp_pos _)]
  simp only [hG] at hGt
  calc g t * exp (b * t) ≤ max (g t) 0 * exp (b * t) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le
    _ ≤ _ := hGt

/-- **Comparison from above.** For `b > 0`, `τ > 0` and `0 ≤ θ ≤ 1`: if `x` is pulsed and
`x' ≤ a - b x` on every period interval `(kτ, (k + 1) τ)` with `k ≥ k₀`, then
`x(t) - ũ(t) ≤ max (x(k₀τ) - ũ(k₀τ)) 0 · e^{-b (t - k₀τ)}` for `t ≥ k₀τ`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Appendix, proof of Theorem 1 (the comparison (A.2)–(A.3)). -/
theorem sub_periodicSolution_le {x x' : ℝ → ℝ} (hb : 0 < b) (hτ : 0 < τ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (k₀ : ℕ) (hx : IsPulsed θ τ x)
    (hd : ∀ k : ℕ, k₀ ≤ k → ∀ t ∈ Ioo (k * τ) ((k + 1) * τ), HasDerivAt x (x' t) t)
    (hle : ∀ k : ℕ, k₀ ≤ k → ∀ t ∈ Ioo (k * τ) ((k + 1) * τ), x' t ≤ a - b * x t) :
    ∀ t, k₀ * τ ≤ t → x t - periodicSolution a b θ τ t ≤
      max (x (k₀ * τ) - periodicSolution a b θ τ (k₀ * τ)) 0 * exp (-b * (t - k₀ * τ)) := by
  have hu := isSolution_periodicSolution (a := a) hb hτ hθ0
  refine le_max_mul_exp_of_pulses (g := fun t => x t - periodicSolution a b θ τ t)
    (g' := fun t => x' t - (a - b * periodicSolution a b θ τ t))
    (r := fun k => (1 - θ) * (x (k * τ) - periodicSolution a b θ τ (k * τ))) hτ k₀
    (fun k hk t ht => (hd k hk t ht).sub (hu.hasDerivAt k t ht))
    (fun k hk t ht => by have := hle k hk t ht; linarith)
    (fun k _ => (hx.left k).sub (hu.pulsed.left k))
    (fun k _ => by
      have := (hx.jump k).sub (hu.pulsed.jump k)
      refine this.congr' (Eventually.of_forall fun s => rfl) |>.trans ?_
      rw [mul_sub])
    (fun k _ => ?_)
  rcases le_total (x (k * τ) - periodicSolution a b θ τ (k * τ)) 0 with hneg | hpos
  · rw [max_eq_right hneg]; nlinarith
  · rw [max_eq_left hpos]; nlinarith

/-- **Comparison from below.** For `b > 0`, `τ > 0` and `0 ≤ θ ≤ 1`: if `x` is pulsed and
`x' ≥ a - b x` on every period interval `(kτ, (k + 1) τ)` with `k ≥ k₀`, then
`ũ(t) - x(t) ≤ max (ũ(k₀τ) - x(k₀τ)) 0 · e^{-b (t - k₀τ)}` for `t ≥ k₀τ`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Appendix, proof of Theorem 1 (the comparison (A.7)–(A.9)). -/
theorem periodicSolution_sub_le {x x' : ℝ → ℝ} (hb : 0 < b) (hτ : 0 < τ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (k₀ : ℕ) (hx : IsPulsed θ τ x)
    (hd : ∀ k : ℕ, k₀ ≤ k → ∀ t ∈ Ioo (k * τ) ((k + 1) * τ), HasDerivAt x (x' t) t)
    (hge : ∀ k : ℕ, k₀ ≤ k → ∀ t ∈ Ioo (k * τ) ((k + 1) * τ), a - b * x t ≤ x' t) :
    ∀ t, k₀ * τ ≤ t → periodicSolution a b θ τ t - x t ≤
      max (periodicSolution a b θ τ (k₀ * τ) - x (k₀ * τ)) 0 * exp (-b * (t - k₀ * τ)) := by
  have hu := isSolution_periodicSolution (a := a) hb hτ hθ0
  refine le_max_mul_exp_of_pulses (g := fun t => periodicSolution a b θ τ t - x t)
    (g' := fun t => (a - b * periodicSolution a b θ τ t) - x' t)
    (r := fun k => (1 - θ) * (periodicSolution a b θ τ (k * τ) - x (k * τ))) hτ k₀
    (fun k hk t ht => (hu.hasDerivAt k t ht).sub (hd k hk t ht))
    (fun k hk t ht => by have := hge k hk t ht; linarith)
    (fun k _ => (hu.pulsed.left k).sub (hx.left k))
    (fun k _ => by
      have := (hu.pulsed.jump k).sub (hx.jump k)
      refine this.congr' (Eventually.of_forall fun s => rfl) |>.trans ?_
      rw [mul_sub])
    (fun k _ => ?_)
  rcases le_total (periodicSolution a b θ τ (k * τ) - x (k * τ)) 0 with hneg | hpos
  · rw [max_eq_right hneg]; nlinarith
  · rw [max_eq_left hpos]; nlinarith

/-- **Global exponential stability of the periodic solution.** For `b > 0`, `τ > 0` and `0 ≤ θ ≤ 1`,
every solution `u` of the linear impulsive equation satisfies
`|u(t) - ũ(t)| ≤ |u(0) - ũ(0)| e^{-bt}` for `t ≥ 0`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 2, Lemma 1 and its proof (Eqs. (17)–(19)). -/
theorem abs_sub_periodicSolution_le {u : ℝ → ℝ} (hb : 0 < b) (hτ : 0 < τ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hu : IsSolution a b θ τ u) {t : ℝ} (ht : 0 ≤ t) :
    |u t - periodicSolution a b θ τ t| ≤ |u 0 - periodicSolution a b θ τ 0| * exp (-b * t) := by
  have h1 := sub_periodicSolution_le hb hτ hθ0 hθ1 0 hu.pulsed (fun k _ => hu.hasDerivAt k)
    (fun k _ t _ => le_rfl) t (by simpa using ht)
  have h2 := periodicSolution_sub_le hb hτ hθ0 hθ1 0 hu.pulsed (fun k _ => hu.hasDerivAt k)
    (fun k _ t _ => le_rfl) t (by simpa using ht)
  simp only [CharP.cast_eq_zero, zero_mul, sub_zero] at h1 h2
  have he := (exp_pos (-b * t)).le
  rw [abs_le]
  constructor
  · have : max (periodicSolution a b θ τ 0 - u 0) 0 ≤ |u 0 - periodicSolution a b θ τ 0| :=
      max_le (by rw [abs_sub_comm]; exact le_abs_self _) (abs_nonneg _)
    nlinarith
  · have : max (u 0 - periodicSolution a b θ τ 0) 0 ≤ |u 0 - periodicSolution a b θ τ 0| :=
      max_le (le_abs_self _) (abs_nonneg _)
    nlinarith

/-- **Global attractivity of the periodic solution.** For `b > 0`, `τ > 0` and `0 ≤ θ ≤ 1`, every
solution `u` of the linear impulsive equation satisfies `u(t) - ũ(t) → 0` as `t → ∞`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 2, Lemma 1. -/
theorem tendsto_sub_periodicSolution {u : ℝ → ℝ} (hb : 0 < b) (hτ : 0 < τ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hu : IsSolution a b θ τ u) :
    Tendsto (fun t => u t - periodicSolution a b θ τ t) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t => |u 0 - periodicSolution a b θ τ 0| * exp (-b * t)) atTop
      (𝓝 0) := by
    have : Tendsto (fun t : ℝ => -b * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith) |>.congr fun _ => rfl
    simpa using (tendsto_exp_atBot.comp this).const_mul |u 0 - periodicSolution a b θ τ 0|
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t => abs_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact abs_sub_periodicSolution_le hb hτ hθ0 hθ1 hu ht

/-- **Uniqueness of the periodic solution.** For `b > 0`, `τ > 0` and `0 ≤ θ ≤ 1`, a solution `p` of
the linear impulsive equation with `p(t + τ) = p(t)` for `t ≥ 0` equals the periodic solution on
`[0, ∞)`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 2, Lemma 1. -/
theorem eq_periodicSolution_of_periodic {p : ℝ → ℝ} (hb : 0 < b) (hτ : 0 < τ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hp : IsSolution a b θ τ p) (hper : ∀ t, 0 ≤ t → p (t + τ) = p t) {t : ℝ}
    (ht : 0 ≤ t) : p t = periodicSolution a b θ τ t := by
  have hpn : ∀ n : ℕ, p (t + n * τ) = p t := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show t + ((n + 1 : ℕ) : ℝ) * τ = (t + n * τ) + τ by push_cast; ring,
        hper _ (by positivity), ih]
  set C := |p 0 - periodicSolution a b θ τ 0|
  have hbound : ∀ n : ℕ, |p t - periodicSolution a b θ τ t| ≤ C * exp (-b * (t + n * τ)) := by
    intro n
    have := abs_sub_periodicSolution_le hb hτ hθ0 hθ1 hp (t := t + n * τ) (by positivity)
    rwa [hpn, periodicSolution_add_nat_mul hτ] at this
  have hlim : Tendsto (fun n : ℕ => C * exp (-b * (t + n * τ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * τ) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hτ
    have h2 : Tendsto (fun n : ℕ => -b * (t + n * τ)) atTop atBot :=
      (tendsto_atTop_add_const_left _ t h1).const_mul_atTop_of_neg (by linarith)
    simpa using (tendsto_exp_atBot.comp h2).const_mul C
  have h0 : |p t - periodicSolution a b θ τ t| ≤ 0 :=
    ge_of_tendsto hlim (Eventually.of_forall hbound)
  have := abs_nonneg (p t - periodicSolution a b θ τ t)
  linarith [abs_eq_zero.mp (le_antisymm h0 this)]

end MathlibExt.Analysis.ODE.ImpulsiveLinear
