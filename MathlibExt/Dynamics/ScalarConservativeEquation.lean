/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.ODE.Basic

/-!
# The scalar conservative equation in the position–velocity plane

A scalar conservative equation has the form `x'' + f(x) = 0`: the acceleration `-f(x)` depends
only on the position. Its phase coordinates are the position `x` and the velocity `y = x'`, so
that the first-order equations are `x' = y` and `y' = -f(x)`. An equilibrium is a constant state of
these two equations. Given an antiderivative `V` of `f`, the energy function in these coordinates
is `H(x, y) = y ^ 2 / 2 + V(x)`.

Solutions are functions of time, defined on a set `I` of times, whose derivatives with respect to
time exist and satisfy the equations at every time of `I`. These are derivatives *within* `I`
(`HasDerivWithinAt`), as for Mathlib's `IsIntegralCurveOn`: on an interval, they are the usual
derivatives, one-sided at an endpoint that belongs to `I`. At a point of `I` that is isolated in
`I` the condition is vacuous, and on such a set solutions are not unique.

## Main definitions

* `phaseField f`: the vector field `(x, y) ↦ (y, -f x)` of the first-order system.
* `IsSolutionOn f I x`: `x` solves `x'' + f(x) = 0` on `I`.
* `IsPhaseSolutionOn f I γ`: the curve `γ = (x, y)` solves `x' = y`, `y' = -f(x)` on `I`; it is
  Mathlib's `IsIntegralCurveOn` of the vector field `phaseField f`.
* `IsEquilibrium f p`: the state `p` is a constant solution of the first-order system.
* `energy V`: the function `H(x, y) = y ^ 2 / 2 + V(x)`.

## Main results

* `isSolutionOn_iff_exists_isPhaseSolutionOn`: `x` solves `x'' + f(x) = 0` exactly when some
  velocity `y` makes `(x, y)` solve the first-order system.
* `isEquilibrium_iff`: the equilibria are the states `(x, 0)` with `f x = 0`.
* `hasDerivWithinAt_energy_comp`: along a solution the energy has derivative `0` when `V' = f`.
* `energy_comp_eq_of_isPhaseSolutionOn_univ`: the energy is constant along a solution defined on
  all times.

## References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§8.1.1, p. 353;
  §8.2.4, pp. 361–362)][lebl2026diffyqs]
-/

@[expose] public section

namespace MathlibExt.Dynamics.ScalarConservativeEquation

open Set

/-- **The vector field of the first-order system.** For `f : ℝ → ℝ` and a state `(x, y)` of the
position–velocity plane, the vector field of the system `x' = y`, `y' = -f(x)` is
`(y, -f x)`.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§8.2.4, p. 361)][lebl2026diffyqs]. -/
def phaseField (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, -f p.1)

/-- **Solution of a scalar conservative equation.** A function `x : ℝ → ℝ` solves the scalar
conservative equation `x'' + f(x) = 0` on a set `I` of times if there is a function `v` such that,
at every time `t ∈ I`, `v t` is the derivative of `x` within `I` and `-f (x t)` is the derivative
of `v` within `I`: the velocity `v` is `x'` and the acceleration `v'` is `-f(x)`.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§8.2.4, p. 361)][lebl2026diffyqs]. -/
def IsSolutionOn (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ → ℝ) : Prop :=
  ∃ v : ℝ → ℝ, (∀ t ∈ I, HasDerivWithinAt x (v t) I t) ∧
    ∀ t ∈ I, HasDerivWithinAt v (-f (x t)) I t

/-- **Solution of the first-order system in the position–velocity plane.** A curve
`γ : ℝ → ℝ × ℝ`, `γ t = (x t, y t)`, solves the system `x' = y`, `y' = -f(x)` on a set `I` of times
if, at every time `t ∈ I`, its derivative within `I` is the vector `(y t, -f (x t))` of the
`phaseField`. This is Mathlib's `IsIntegralCurveOn` of the time-independent vector field
`phaseField f` (`isPhaseSolutionOn_iff_isIntegralCurveOn`). Derivatives within `I` are the usual
derivatives on an interval, one-sided at an endpoint that belongs to `I`; at a point isolated in
`I` the condition is vacuous.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§8.1.1, p. 352; §8.2.4, p. 361)][lebl2026diffyqs]. -/
def IsPhaseSolutionOn (f : ℝ → ℝ) (I : Set ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  IsIntegralCurveOn γ (fun _ => phaseField f) I

/-- **Equilibrium of a scalar conservative equation.** A state `p = (x₀, y₀)` of the
position–velocity plane is an equilibrium of the system `x' = y`, `y' = -f(x)` if the constant
curve `t ↦ p` solves the system at all times: it is a global integral curve (Mathlib's
`IsIntegralCurve`) of the vector field `phaseField f`.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§8.1.1, p. 353)][lebl2026diffyqs]. -/
def IsEquilibrium (f : ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  IsIntegralCurve (fun _ => p) (fun _ => phaseField f)

/-- **Energy function of a scalar conservative equation.** For `V : ℝ → ℝ`, the energy function
is `H(x, y) = y ^ 2 / 2 + V(x)`. It is the energy of `x'' + f(x) = 0` when `V` is an antiderivative
of `f`, that is, when `V' = f`; the definition itself does not assume this.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§8.2.4, p. 361)][lebl2026diffyqs]. -/
noncomputable def energy (V : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 ^ 2 / 2 + V p.1

variable {f V : ℝ → ℝ} {I : Set ℝ} {γ : ℝ → ℝ × ℝ}

/-- A solution of the first-order system on `I` is an integral curve on `I` of the vector field
`phaseField f` in the sense of Mathlib. -/
theorem isPhaseSolutionOn_iff_isIntegralCurveOn :
    IsPhaseSolutionOn f I γ ↔ IsIntegralCurveOn γ (fun _ => phaseField f) I :=
  Iff.rfl

/-- A state is an equilibrium exactly when the constant curve at it solves the first-order system
at all times. -/
theorem isEquilibrium_iff_isPhaseSolutionOn_univ {p : ℝ × ℝ} :
    IsEquilibrium f p ↔ IsPhaseSolutionOn f univ fun _ => p :=
  isIntegralCurveOn_univ.symm

/-- A curve `γ = (x, y)` solves the first-order system `x' = y`, `y' = -f(x)` on `I` exactly when
its two coordinate functions have these derivatives within `I` at every time of `I`.

Derived here from the definition, as the first-order system of the source (§8.2.4, p. 361). -/
theorem isPhaseSolutionOn_iff :
    IsPhaseSolutionOn f I γ ↔
      (∀ t ∈ I, HasDerivWithinAt (fun s => (γ s).1) (γ t).2 I t) ∧
        ∀ t ∈ I, HasDerivWithinAt (fun s => (γ s).2) (-f (γ t).1) I t := by
  constructor
  · intro h
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · exact HasFDerivAt.comp_hasDerivWithinAt t (hasFDerivAt_fst (𝕜 := ℝ)) (h t ht)
    · exact HasFDerivAt.comp_hasDerivWithinAt t (hasFDerivAt_snd (𝕜 := ℝ)) (h t ht)
  · rintro ⟨h₁, h₂⟩ t ht
    exact (h₁ t ht).prodMk (h₂ t ht)

/-- A function `x` solves `x'' + f(x) = 0` on `I` exactly when, for some velocity `y`, the curve
`t ↦ (x t, y t)` solves the first-order system `x' = y`, `y' = -f(x)` on `I`.

Derived here, as the passage from the second-order equation to the first-order system of the
source (§8.2.4, p. 361). -/
theorem isSolutionOn_iff_exists_isPhaseSolutionOn {x : ℝ → ℝ} :
    IsSolutionOn f I x ↔ ∃ y : ℝ → ℝ, IsPhaseSolutionOn f I fun t => (x t, y t) := by
  constructor
  · rintro ⟨v, hx, hv⟩
    exact ⟨v, isPhaseSolutionOn_iff.mpr ⟨hx, hv⟩⟩
  · rintro ⟨y, h⟩
    obtain ⟨h₁, h₂⟩ := isPhaseSolutionOn_iff.mp h
    exact ⟨y, h₁, h₂⟩

/-- The equilibria of the system `x' = y`, `y' = -f(x)` are the states `(x₀, 0)` with
`f x₀ = 0`.

Derived here, as the critical points of the source (§8.2.4, p. 362: all critical points occur when
`y = 0`, at the points of the `x`-axis where `f(x) = 0`). -/
theorem isEquilibrium_iff {p : ℝ × ℝ} : IsEquilibrium f p ↔ p.2 = 0 ∧ f p.1 = 0 := by
  constructor
  · intro h
    have h0 : HasDerivAt (fun _ : ℝ => p) (phaseField f p) 0 := h 0
    have h1 : HasDerivAt (fun _ : ℝ => p) (0 : ℝ × ℝ) 0 := hasDerivAt_const 0 p
    have := h0.unique h1
    simp only [phaseField, Prod.mk_eq_zero, neg_eq_zero] at this
    exact ⟨this.1, this.2⟩
  · rintro ⟨h₁, h₂⟩ t
    have : phaseField f p = 0 := by simp [phaseField, h₁, h₂]
    simpa [this] using hasDerivAt_const t p

/-- **Derivative of the energy along a solution.** Let `V` be an antiderivative of `f`. If
`γ = (x, y)` solves the system `x' = y`, `y' = -f(x)` on `I`, then the energy `y ^ 2 / 2 + V(x)`
has derivative `0` within `I` at every time of `I`.

Derived here, from the chain rule: `y y' + V'(x) x' = -y f(x) + f(x) y = 0`. The source
(§8.2.4, p. 361) states that the value of the energy is conserved on every trajectory. -/
theorem hasDerivWithinAt_energy_comp (hV : ∀ x, HasDerivAt V (f x) x)
    (hγ : IsPhaseSolutionOn f I γ) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s => energy V (γ s)) 0 I t := by
  obtain ⟨h₁, h₂⟩ := isPhaseSolutionOn_iff.mp hγ
  have hx := h₁ t ht
  have hy := h₂ t ht
  have := (hy.fun_pow 2).div_const 2 |>.add (HasDerivAt.comp_hasDerivWithinAt t (hV (γ t).1) hx)
  have hF : (fun s => energy V (γ s)) =
      (fun x => (γ x).2 ^ 2 / 2) + V ∘ fun s => (γ s).1 := rfl
  rw [hF]
  refine this.congr_deriv ?_
  push_cast
  ring

/-- **The energy is constant along a solution.** Let `V` be an antiderivative of `f`. If
`γ = (x, y)` solves the system `x' = y`, `y' = -f(x)` at all times, then
the energy `y ^ 2 / 2 + V(x)` takes the same value at all times.

Derived here, from `hasDerivWithinAt_energy_comp`. The source (§8.2.4, p. 361) states that the
value of the energy is conserved on every trajectory. -/
theorem energy_comp_eq_of_isPhaseSolutionOn_univ (hV : ∀ x, HasDerivAt V (f x) x)
    (hγ : IsPhaseSolutionOn f univ γ) (s t : ℝ) : energy V (γ s) = energy V (γ t) := by
  refine is_const_of_deriv_eq_zero (f := fun s => energy V (γ s)) (fun u => ?_) (fun u => ?_) s t
  · exact (hasDerivWithinAt_energy_comp hV hγ (mem_univ u)).differentiableWithinAt.differentiableAt
      Filter.univ_mem
  · exact ((hasDerivWithinAt_energy_comp hV hγ (mem_univ u)).hasDerivAt Filter.univ_mem).deriv

end MathlibExt.Dynamics.ScalarConservativeEquation
