/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Radial dynamics of the Ott–Antonsen order parameter

For real coupling `K` and centre frequency `ω₀`, with Lorentzian width `Δ = 1`, no drive and
`Ω = ω₀`, the order-parameter field is radial. If the derivative of a complex curve at `t` is
this field at `r t` and `r t ≠ 0`, its norm satisfies the scalar cubic equation and its normalized
phase has derivative zero at `t`. The phase is expressed by `r / ‖r‖` without choosing an angle.

## References

* Edward Ott and Thomas M. Antonsen, *Low dimensional behavior of large systems of globally
  coupled oscillators*, Chaos 18 (2008), 037113-1–037113-6, https://doi.org/10.1063/1.2930766.
  See §III, Eq. (10) and the sentence immediately after it (p. 037113-3), and §IV.B,
  Eq. (14) (p. 037113-4).
-/

open Complex

namespace WantedExt.Biology.Neuroscience.OttAntonsenWanted

@[expose] public section

/-- The right-hand side of the order-parameter equation (14) for the Lorentzian frequency density
with `Δ = 1` centred at `ω₀`, with coupling `K` and drive `Λ` at frequency `Ω`:
`-(1/2)((K r + Λ)‾ r² - (K r + Λ)) - (1 + i (Ω - ω₀)) r`. -/
noncomputable def orderField (K Λ Ω ω₀ : ℝ) (r : ℂ) : ℂ :=
  -(1 / 2) * ((starRingEnd ℂ) (K * r + Λ) * r ^ 2 - (K * r + Λ)) - (1 + I * (Ω - ω₀)) * r

end

end WantedExt.Biology.Neuroscience.OttAntonsenWanted

namespace Domains.Biology.Neuroscience.OttAntonsenOrder

open WantedExt.Biology.Neuroscience.OttAntonsenWanted

@[expose] public section

/-- **Radial form of the undriven order field.** In the frame rotating at the centre frequency
`ω₀`, the order field with zero drive multiplies the state by a real scalar. -/
theorem orderField_undriven_eq_smul (K ω₀ : ℝ) (z : ℂ) :
    orderField K 0 ω₀ ω₀ z = (-(1 - K / 2) - K / 2 * ‖z‖ ^ 2) • z := by
  have hconj : (starRingEnd ℂ) ((K : ℂ) * z) * z ^ 2 = (K : ℂ) * (‖z‖ ^ 2 : ℝ) * z := by
    rw [map_mul, Complex.conj_ofReal]
    calc
      _ = (K : ℂ) * ((starRingEnd ℂ) z * z) * z := by ring
      _ = _ := by rw [Complex.conj_mul', Complex.ofReal_pow]
  simp only [orderField, ofReal_zero, add_zero, sub_self, mul_zero, hconj, real_smul]
  push_cast
  ring

/-- **The Kuramoto reduction** (Ott and Antonsen 2008, Eq. (10)). Let `K` and `ω₀` be real, and
let `r` solve Eq. (14) without drive and in the frame rotating at `ω₀`
(`r' = orderField K 0 ω₀ ω₀ r` at `t`), with `r t ≠ 0`. Then `ρ = |r|` satisfies
`ρ' = -(1 - K/2) ρ - (K/2) ρ³` at `t`, and the phase `r / |r|` has derivative `0` at `t`.

Source: Ott and Antonsen (2008), Eq. (10). -/
theorem hasDerivAt_norm_order (K ω₀ : ℝ) (r : ℝ → ℂ) (t : ℝ)
    (hr : HasDerivAt r (orderField K 0 ω₀ ω₀ (r t)) t) (hr0 : r t ≠ 0) :
    HasDerivAt (fun s => ‖r s‖) (-(1 - K / 2) * ‖r t‖ - K / 2 * ‖r t‖ ^ 3) t ∧
      HasDerivAt (fun s => r s / (‖r s‖ : ℂ)) 0 t := by
  let c := -(1 - K / 2) - K / 2 * ‖r t‖ ^ 2
  have hrad : HasDerivAt r (c • r t) t := by
    rw [orderField_undriven_eq_smul] at hr
    exact hr
  have hn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hr0
  have hsq : HasDerivAt (fun s => ‖r s‖ ^ 2) (2 * (c * ‖r t‖ ^ 2)) t := by
    simpa only [real_inner_smul_right, real_inner_self_eq_norm_sq] using hrad.norm_sq
  have hscale : 2 * (c * ‖r t‖ ^ 2) / (2 * ‖r t‖) = c * ‖r t‖ := by
    field_simp
  have habs : HasDerivAt (fun s => ‖r s‖) (c * ‖r t‖) t := by
    simpa only [Real.sqrt_sq (norm_nonneg _), hscale] using hsq.sqrt (pow_ne_zero 2 hn)
  constructor
  · convert habs using 1
    dsimp [c]
    ring
  · have hphase := hrad.div habs.ofReal_comp (Complex.ofReal_ne_zero.mpr hn)
    convert hphase using 1
    simp only [real_smul, Complex.ofReal_mul]
    ring

end

end Domains.Biology.Neuroscience.OttAntonsenOrder
