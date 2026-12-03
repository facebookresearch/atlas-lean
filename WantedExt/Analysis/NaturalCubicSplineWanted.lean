/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Interpolation.NaturalCubicSpline

/-!
# Natural cubic splines (wanted)

A cubic spline with strictly increasing knots `t₀ < ⋯ < tₙ` interpolating real data
`yᵢ` is a real function that agrees on each closed knot interval with a polynomial
piece of degree at most three, takes the value `yᵢ` at each knot, and whose adjacent
pieces match in value and in their first and second derivatives at every interior
knot. It is natural when the second derivatives of the two outer pieces vanish at
the endpoints. The interpolation and smoothness conditions are `4n - 2` linear
equations for the `4n` polynomial coefficients; the two natural end conditions fix
the remaining freedom, so for every strictly increasing knot vector and every data
vector there is exactly one tuple of polynomial pieces satisfying all the conditions.

`IsCubicSpline` records the general (not necessarily natural) notion. The wanted
result states that `MathlibExt.Interpolation.IsNaturalCubicSpline` is exactly this
notion together with the two natural end conditions, and that the polynomial pieces
satisfying the interpolation, smoothness and natural end conditions exist and are
unique.

## References

* Doron Levy, *Introduction to Numerical Analysis*, lecture notes, Department of
  Mathematics, University of Maryland, January 4, 2021, §3.10.1, equations (3.52)–(3.54),
  the equation count that follows, and the natural end conditions (3.57).
  https://www.math.umd.edu/~dlevy/resources/notes.pdf
-/

@[expose] public section

namespace MathlibExt.Interpolation

open Polynomial

/-- **Cubic spline pieces.** For `n + 2` real knots `t`, real data `y`, a real function
`s` and `n + 1` real polynomial pieces `p`, this holds when every piece has degree at
most three and agrees with `s` on its closed knot interval, `s` takes the value `y`
at every knot, and adjacent pieces have equal values and equal first and second
derivatives at every interior knot. See Doron Levy, *Introduction to Numerical
Analysis*, §3.10.1, (3.52)–(3.54). -/
def IsCubicSplinePieces {n : ℕ} (t y : Fin (n + 2) → ℝ) (s : ℝ → ℝ)
    (p : Fin (n + 1) → ℝ[X]) : Prop :=
  (∀ i, (p i).natDegree ≤ 3 ∧ Set.EqOn s (p i).eval (Set.Icc (t i.castSucc) (t i.succ))) ∧
  (∀ j, s (t j) = y j) ∧
  (∀ i : Fin n, let x := t i.succ.castSucc
    (p i.castSucc).eval x = (p i.succ).eval x ∧
    (p i.castSucc).derivative.eval x = (p i.succ).derivative.eval x ∧
    (p i.castSucc).derivative.derivative.eval x = (p i.succ).derivative.derivative.eval x)

/-- **Cubic spline.** For `n + 2` real knots `t` and real data `y`, `s` is a cubic
spline when the knots are strictly increasing and some degree-at-most-three polynomial
pieces agree with `s` on the closed knot intervals, interpolate `y` at the knots, and
match through the second derivatives at the interior knots. Nothing is required of `s`
outside the outer knot interval. See Doron Levy, *Introduction to Numerical Analysis*,
§3.10.1, (3.52)–(3.54). -/
def IsCubicSpline {n : ℕ} (t y : Fin (n + 2) → ℝ) (s : ℝ → ℝ) : Prop :=
  StrictMono t ∧ ∃ p : Fin (n + 1) → ℝ[X], IsCubicSplinePieces t y s p

/-- **Natural cubic spline pieces.** For `n + 2` real knots `t` and real data `y`, this
holds of `n + 1` real polynomial pieces `p` when every piece has degree at most three,
every piece takes the prescribed values at both of its endpoint knots, adjacent pieces
have equal first and second derivatives at every interior knot, and the second
derivatives of the two outer pieces vanish at the endpoints. Value continuity at
interior knots is then automatic, since both incident pieces take the value `y` there
(cf. `isNaturalCubicSpline_iff`). These are the `4 * (n + 1)` linear conditions on the
`4 * (n + 1)` polynomial coefficients whose unique solvability is the content of the
equation count. See Doron Levy, *Introduction to Numerical Analysis*, §3.10.1,
(3.52)–(3.54) and (3.57). -/
def IsNaturalCubicSplinePieces {n : ℕ} (t y : Fin (n + 2) → ℝ)
    (p : Fin (n + 1) → ℝ[X]) : Prop :=
  (∀ i, (p i).natDegree ≤ 3) ∧
  (∀ i, (p i).eval (t i.castSucc) = y i.castSucc ∧
    (p i).eval (t i.succ) = y i.succ) ∧
  (∀ i : Fin n, let x := t i.succ.castSucc
    (p i.castSucc).derivative.eval x = (p i.succ).derivative.eval x ∧
    (p i.castSucc).derivative.derivative.eval x = (p i.succ).derivative.derivative.eval x) ∧
  (p 0).derivative.derivative.eval (t 0) = 0 ∧
  (p (Fin.last n)).derivative.derivative.eval (t (Fin.last (n + 1))) = 0

/-- **Natural cubic spline characterization with existence and uniqueness.** For `n + 2`
real knots `t` and real data `y`, `s` is a natural cubic spline exactly when the knots
are strictly increasing and there are `n + 1` real polynomial pieces of degree at most
three agreeing with `s` on the closed knot intervals, taking the values `y` at the
knots, matching in value and in first and second derivatives at the interior knots,
and with zero second derivative at both outer endpoints. Moreover, for every strictly
increasing knot vector the polynomial pieces satisfying the interpolation, smoothness
and natural end conditions exist and are unique: with `m = n + 1` intervals, the
`4m - 2` interpolation and smoothness equations together with the two natural end
conditions determine the `4m` coefficients (the page's count with its `n = m`).

Source: D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of
Mathematics, University of Maryland, version of 4 January 2021, Section 3.10.1, the
definition of a cubic spline with conditions (3.52)–(3.54), the count of equations
that follows, and the natural end conditions (3.57),
https://www.math.umd.edu/~dlevy/resources/notes.pdf. -/
public theorem_wanted isNaturalCubicSpline_iff_and_exists_unique
    {n : ℕ} {t y : Fin (n + 2) → ℝ} {s : ℝ → ℝ} :
    (IsNaturalCubicSpline t y s ↔
      StrictMono t ∧
        ∃ p : Fin (n + 1) → ℝ[X],
          IsCubicSplinePieces t y s p ∧
            (p 0).derivative.derivative.eval (t 0) = 0 ∧
            (p (Fin.last n)).derivative.derivative.eval (t (Fin.last (n + 1))) = 0) ∧
    (StrictMono t → ∃! p : Fin (n + 1) → ℝ[X], IsNaturalCubicSplinePieces t y p)

end MathlibExt.Interpolation
