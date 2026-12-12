/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LaSalle

/-!
# Well-posedness and stability of an autonomous ODE on a set

For an autonomous ODE `x' = f(x)` whose state space is a set `K`, this file names the forward
solutions that stay in `K`, well-posedness on `K` (solutions from every point of `K` that stay in
`K` and depend Lipschitz-continuously on their initial values), and Lyapunov stability of a point
relative to the solutions in `K`. Working relative to `K` matters when `f` is only meaningful on
`K`, as for epidemic models whose right-hand side has a quotient that `K` keeps bounded.

## Main definitions

* `IsSolutionIn f K x`: `x` solves `x' = f(x)` on `[0, ∞)` and stays in `K`.
* `IsWellPosedOn f K`: every point of `K` starts a solution in `K`, and two solutions in `K`
  satisfy `‖x t - y t‖ ≤ exp (L t) ‖x 0 - y 0‖` for one constant `L`.
* `IsLyapunovStableIn f K p`: solutions in `K` that start near `p` stay near `p`.

## Main results

* `IsWellPosedOn.eqOn_Ici`: on a set where the ODE is well posed, two solutions in `K` with the
  same initial value agree on `[0, ∞)`.
* `isSolutionIn_const`: an equilibrium in `K` is a constant solution in `K`.

## References

* H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §3.1–§3.2 (existence,
  uniqueness and continuous dependence on initial conditions) and §4.1, Definition 4.1 (p. 112).
-/

@[expose] public section

open Set

namespace MathlibExt.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Solution in a set.** `x` solves the autonomous ODE `x' = f(x)` on `[0, ∞)`, with the
derivative at `t` taken within `[0, ∞)` (so one-sided at `t = 0`), and `x t ∈ K` for every
`t ≥ 0`.

Source: H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §3.1, solutions of
`ẋ = f(x)` on `[t₀, t₁]` with `t₀ = 0`, restricted here to stay in `K`. -/
def IsSolutionIn (f : E → E) (K : Set E) (x : ℝ → E) : Prop :=
  IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧ ∀ t, 0 ≤ t → x t ∈ K

/-- **Well-posedness on a set.** The ODE `x' = f(x)` is well posed on `K`: through every point of
`K` there is a solution on `[0, ∞)` that stays in `K` (`IsForwardInvariant`), and there is a
constant `L` such that any two solutions `x`, `y` in `K` satisfy
`‖x t - y t‖ ≤ exp (L t) ‖x 0 - y 0‖` for all `t ≥ 0`. When `x 0 = y 0` the bound forces
`x t = y t` for all `t ≥ 0`.

Source: H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §3.1 (existence and
uniqueness) and §3.2 (continuous dependence on initial conditions), with solutions required to
stay in `K` and to exist on all of `[0, ∞)`. -/
def IsWellPosedOn (f : E → E) (K : Set E) : Prop :=
  IsForwardInvariant f K ∧ ∃ L : ℝ, ∀ x y : ℝ → E, IsSolutionIn f K x → IsSolutionIn f K y →
    ∀ t, 0 ≤ t → ‖x t - y t‖ ≤ Real.exp (L * t) * ‖x 0 - y 0‖

/-- **Lyapunov stability relative to a set.** For every `r > 0` there is `δ > 0` such that every
solution `x` of `x' = f(x)` in `K` with `‖x 0 - p‖ < δ` satisfies `‖x t - p‖ < r` for all
`t ≥ 0`. The point `p` is *unstable* in `K` when this fails.

Source: H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.1, Definition 4.1
(p. 112), with the equilibrium shifted from the origin to `p` and only solutions in `K`
compared. -/
def IsLyapunovStableIn (f : E → E) (K : Set E) (p : E) : Prop :=
  ∀ r > 0, ∃ δ > 0, ∀ x : ℝ → E, IsSolutionIn f K x → ‖x 0 - p‖ < δ →
    ∀ t, 0 ≤ t → ‖x t - p‖ < r

/-- **Uniqueness from well-posedness.** If `x' = f(x)` is well posed on `K`, two solutions in
`K` with the same initial value agree at every `t ≥ 0`.

Source: derived here. -/
theorem IsWellPosedOn.eqOn_Ici {f : E → E} {K : Set E} (h : IsWellPosedOn f K)
    {x y : ℝ → E} (hx : IsSolutionIn f K x) (hy : IsSolutionIn f K y) (h0 : x 0 = y 0) :
    EqOn x y (Ici 0) := by
  obtain ⟨L, hL⟩ := h.2
  intro t ht
  have := hL x y hx hy t ht
  rw [h0, sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- **Equilibria are constant solutions.** If `f p = 0` and `p ∈ K`, the constant path at `p`
is a solution of `x' = f(x)` in `K`.

Source: derived here. -/
theorem isSolutionIn_const {f : E → E} {K : Set E} {p : E} (hf : f p = 0) (hp : p ∈ K) :
    IsSolutionIn f K (fun _ => p) := by
  refine ⟨fun t _ => ?_, fun _ _ => hp⟩
  simpa only [hf] using hasDerivWithinAt_const t (Ici (0 : ℝ)) p

end MathlibExt.Analysis.ODE
