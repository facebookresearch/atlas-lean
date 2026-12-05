/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

/-!
# Volterra-type Lyapunov integrals

For `φ : ℝ → ℝ` and `a : ℝ`, `lyapunovIntegral φ a x = ∫ₐˣ (1 - φ(a) / φ(σ)) dσ`. Let `φ` be
continuous, positive and strictly increasing on `(0, ∞)`, and `a > 0`. Then on `(0, ∞)` the
integral is differentiable in `x` with derivative `1 - φ(a) / φ(x)`, which has the sign of
`x - a`; so it decreases strictly on `(0, a]`, increases strictly on `[a, ∞)`, vanishes at `a`
and is nonnegative. For `φ = id` and `a, x > 0` it is the Volterra function
`x - a - a log (x / a)`. Korobeinikov and Maini build Lyapunov functions for epidemic models
with incidence `h(S) g(I)` from these integrals, with `φ = h` and `φ = g`.

## Main definitions

* `lyapunovIntegral`: the integral `∫ₐˣ (1 - φ(a) / φ(σ)) dσ`.

## Main results

* `hasDerivAt_lyapunovIntegral`: its derivative in `x`.
* `lyapunovIntegral_strictAntiOn`, `lyapunovIntegral_strictMonoOn`: it decreases strictly on
  `(0, a]` and increases strictly on `[a, ∞)`.
* `lyapunovIntegral_nonneg`: it is nonnegative on `(0, ∞)`.

## Implementation notes

The derivative is the fundamental theorem of calculus, `intervalIntegral.integral_hasDerivAt_right`,
and the monotonicity follows from the sign of the derivative. Supporting public lemmas:
`lyapunovIntegral_self` (the integral vanishes at `x = a`) and `lyapunovIntegral_id` (for `φ = id`
and `a, x > 0` it is `x - a - a log (x / a)`, from `integral_inv_of_pos`).

## References

* A. Korobeinikov and P. K. Maini, "Non-linear incidence and stability of infectious disease
  models", Math. Med. Biol. 22 (2005) 113–128, Eq. (4.4).
-/

@[expose] public section

open Set

namespace MathlibExt.Analysis.ODE.LyapunovIntegral

/-- **Volterra-type Lyapunov integral.** For `φ : ℝ → ℝ` and `a, x : ℝ`, the interval integral
`∫ₐˣ (1 - φ(a) / φ(σ)) dσ`, with a quotient by `φ(σ) = 0` read as `0` and the integral of a
non-integrable function read as `0`.

The source's version: the term `S - h(S*) ∫ₐˢ dτ / h(τ)` of the Lyapunov function (4.4), for `h`
positive and increasing, where `a`, with `0 < a ≪ 1`, is an arbitrary positive constant that is not
fixed and can be made sufficiently small, and the function is considered for `S ≥ a`; it differs
from `lyapunovIntegral h S* S` by a constant.

Source: A. Korobeinikov and P. K. Maini, "Non-linear incidence and stability of infectious
disease models", Math. Med. Biol. 22 (2005) 113–128, Eq. (4.4). -/
noncomputable def lyapunovIntegral (φ : ℝ → ℝ) (a x : ℝ) : ℝ :=
  ∫ σ in a..x, (1 - φ a / φ σ)

variable {φ : ℝ → ℝ} {a : ℝ}

theorem lyapunovIntegral_self (φ : ℝ → ℝ) (a : ℝ) : lyapunovIntegral φ a a = 0 :=
  intervalIntegral.integral_same

/-- **Derivative of the Lyapunov integral.** Let `φ` be continuous and positive on `(0, ∞)`, and
`a > 0`. At every `x > 0`, `lyapunovIntegral φ a` has derivative `1 - φ(a) / φ(x)`.

The source's version: the Lyapunov function (4.4), defined for `S, E, I ≥ a`, has the partial
derivatives `∂V/∂S = 1 - h(S*)/h(S)` and `∂V/∂I = B (1 - g(I*)/g(I))`.

Source: Korobeinikov and Maini (2005), Section 4, after Eq. (4.4); the statement for any `φ`
continuous and positive on `(0, ∞)` and any base point `a > 0` is derived here, from the
fundamental theorem of calculus. -/
theorem hasDerivAt_lyapunovIntegral (hc : ContinuousOn φ (Ioi 0)) (hp : ∀ x, 0 < x → 0 < φ x)
    (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (lyapunovIntegral φ a) (1 - φ a / φ x) x := by
  have hcont : ContinuousOn (fun σ => 1 - φ a / φ σ) (Ioi 0) :=
    continuousOn_const.sub (continuousOn_const.div hc fun σ hσ => (hp σ hσ).ne')
  have hsub : uIcc a x ⊆ Ioi 0 := fun σ hσ => by
    rcases mem_uIcc.1 hσ with h | h
    · exact ha.trans_le h.1
    · exact hx.trans_le h.1
  unfold lyapunovIntegral
  exact intervalIntegral.integral_hasDerivAt_right ((hcont.mono hsub).intervalIntegrable)
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hcont.continuousAt (Ioi_mem_nhds hx))

/-- **The Lyapunov integral increases to the right of its base point.** Let `φ` be continuous,
positive and strictly increasing on `(0, ∞)`, and `a > 0`. Then `lyapunovIntegral φ a` is strictly
increasing on `[a, ∞)`.

The source's version: since `h` and `g` grow monotonically, so do the partial derivatives
`∂V/∂S = 1 - h(S*)/h(S)` and `∂V/∂I = B (1 - g(I*)/g(I))` of the Lyapunov function (4.4), which
vanish at the endemic equilibrium `Q*`; hence `Q*` is the only extremum of (4.4).

Source: Korobeinikov and Maini (2005), Section 4, after Eq. (4.4); the statement for any `φ`
continuous, positive and strictly increasing on `(0, ∞)` and any base point `a > 0` is derived
here, from the sign of the derivative. -/
theorem lyapunovIntegral_strictMonoOn (hc : ContinuousOn φ (Ioi 0))
    (hp : ∀ x, 0 < x → 0 < φ x) (hm : StrictMonoOn φ (Ioi 0)) (ha : 0 < a) :
    StrictMonoOn (lyapunovIntegral φ a) (Ici a) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici a) (fun x hx => ?_) (fun x hx => ?_)
  · exact (hasDerivAt_lyapunovIntegral hc hp ha (ha.trans_le hx)).continuousAt.continuousWithinAt
  · rw [interior_Ici] at hx
    have hx0 : 0 < x := ha.trans hx
    rw [(hasDerivAt_lyapunovIntegral hc hp ha hx0).deriv]
    have : φ a / φ x < 1 := (div_lt_one (hp x hx0)).2 (hm ha hx0 hx)
    linarith

/-- **The Lyapunov integral decreases to the left of its base point.** Let `φ` be continuous,
positive and strictly increasing on `(0, ∞)`, and `a > 0`. Then `lyapunovIntegral φ a` is strictly
decreasing on `(0, a]`.

The source's version: since `h` and `g` grow monotonically, so do the partial derivatives
`∂V/∂S = 1 - h(S*)/h(S)` and `∂V/∂I = B (1 - g(I*)/g(I))` of the Lyapunov function (4.4), which
vanish at the endemic equilibrium `Q*`; hence `Q*` is the only extremum of (4.4).

Source: Korobeinikov and Maini (2005), Section 4, after Eq. (4.4); the statement for any `φ`
continuous, positive and strictly increasing on `(0, ∞)` and any base point `a > 0` is derived
here, from the sign of the derivative. -/
theorem lyapunovIntegral_strictAntiOn (hc : ContinuousOn φ (Ioi 0))
    (hp : ∀ x, 0 < x → 0 < φ x) (hm : StrictMonoOn φ (Ioi 0)) (ha : 0 < a) :
    StrictAntiOn (lyapunovIntegral φ a) (Ioc 0 a) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 a) (fun x hx => ?_) (fun x hx => ?_)
  · exact (hasDerivAt_lyapunovIntegral hc hp ha hx.1).continuousAt.continuousWithinAt
  · rw [interior_Ioc] at hx
    rw [(hasDerivAt_lyapunovIntegral hc hp ha hx.1).deriv]
    have : 1 < φ a / φ x := (one_lt_div (hp x hx.1)).2 (hm hx.1 ha hx.2)
    linarith

/-- **The Lyapunov integral is nonnegative.** Let `φ` be continuous, positive and strictly
increasing on `(0, ∞)`, and `a > 0`. Then `lyapunovIntegral φ a x ≥ 0` for every `x > 0`, with
`lyapunovIntegral φ a a = 0`.

The source's version: the endemic equilibrium `Q*` is the global minimum of the Lyapunov function
(4.4), which is therefore bounded from below.

Source: Korobeinikov and Maini (2005), Section 4, after Eq. (4.4); the statement for any `φ`
continuous, positive and strictly increasing on `(0, ∞)` and any base point `a > 0` is derived
here, from `lyapunovIntegral_strictAntiOn` and `lyapunovIntegral_strictMonoOn`. -/
theorem lyapunovIntegral_nonneg (hc : ContinuousOn φ (Ioi 0)) (hp : ∀ x, 0 < x → 0 < φ x)
    (hm : StrictMonoOn φ (Ioi 0)) (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    0 ≤ lyapunovIntegral φ a x := by
  rcases le_total x a with hxa | hxa
  · have := (lyapunovIntegral_strictAntiOn hc hp hm ha).antitoneOn ⟨hx, hxa⟩ ⟨ha, le_rfl⟩ hxa
    rwa [lyapunovIntegral_self] at this
  · have := (lyapunovIntegral_strictMonoOn hc hp hm ha).monotoneOn (mem_Ici.2 le_rfl)
      (mem_Ici.2 hxa) hxa
    rwa [lyapunovIntegral_self] at this

theorem lyapunovIntegral_id {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    lyapunovIntegral id a x = x - a - a * Real.log (x / a) := by
  have hne : ∀ σ ∈ uIcc a x, σ ≠ 0 := fun σ hσ => by
    rcases mem_uIcc.1 hσ with h | h
    · exact (ha.trans_le h.1).ne'
    · exact (hx.trans_le h.1).ne'
  have hi : IntervalIntegrable (fun σ : ℝ => σ⁻¹) MeasureTheory.volume a x :=
    intervalIntegral.intervalIntegrable_inv hne continuousOn_id
  unfold lyapunovIntegral
  simp only [id, div_eq_mul_inv]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hi.const_mul a),
    intervalIntegral.integral_const_mul, integral_inv_of_pos ha hx, intervalIntegral.integral_const,
    smul_eq_mul, mul_one, div_eq_mul_inv]

end MathlibExt.Analysis.ODE.LyapunovIntegral
