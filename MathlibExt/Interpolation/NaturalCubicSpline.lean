/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

/-!
# Natural cubic splines

For strictly increasing real knots and real data, a natural cubic spline interpolates
those data by polynomials of degree at most three on the closed knot intervals.
Adjacent pieces match in value and in their first and second derivatives, and the
outer endpoint second derivatives vanish. The spline is represented by a real function
whose values off the knot interval do not matter.

Levy (§3.10.1, after (3.54)) counts $4m$ coefficients for $m$ pieces of degree
at most three. Interpolation at both ends of each piece gives $2m$ linear
conditions, and matching the first and second derivatives at the $m - 1$ interior
knots gives $2(m - 1)$ more, for $4m - 2$ equations before the two natural endpoint
conditions.

## References

* Doron Levy, *Introduction to Numerical Analysis*, lecture notes, Department of
  Mathematics, University of Maryland, January 4, 2021, §3.10.1, equations (3.52)–(3.54),
  the equation count that follows, and (3.57).
  https://www.math.umd.edu/~dlevy/resources/notes.pdf
-/

public section

namespace MathlibExt.Interpolation

open Polynomial

/-- **Natural cubic spline.** For `n + 2` real knots `t` and real data `y`, `s` is a
natural cubic spline if the knots are strictly increasing and there are `n + 1`
real polynomial pieces of degree at most three (including the zero polynomial).
On each closed interval between consecutive knots, `s` agrees with its piece.
It takes the value `y` at each knot, and at each interior knot the adjacent pieces
have equal values and equal first and second derivatives. At each outer endpoint,
the second derivative of its incident piece is zero. For one piece there are no
join conditions. Nothing is required of `s` outside the outer knot interval.
See Doron Levy, *Introduction to Numerical Analysis*, §3.10.1, (3.52)–(3.54) and (3.57). -/
def IsNaturalCubicSpline {n : ℕ} (t y : Fin (n + 2) → ℝ) (s : ℝ → ℝ) : Prop :=
  StrictMono t ∧
    ∃ p : Fin (n + 1) → ℝ[X],
      (∀ i, (p i).natDegree ≤ 3 ∧ Set.EqOn s (p i).eval (Set.Icc (t i.castSucc) (t i.succ))) ∧
      (∀ j, s (t j) = y j) ∧
      (∀ i : Fin n, let x := t i.succ.castSucc
        (p i.castSucc).eval x = (p i.succ).eval x ∧
        (p i.castSucc).derivative.eval x = (p i.succ).derivative.eval x ∧
        (p i.castSucc).derivative.derivative.eval x = (p i.succ).derivative.derivative.eval x) ∧
      (p 0).derivative.derivative.eval (t 0) = 0 ∧
      (p (Fin.last n)).derivative.derivative.eval (t (Fin.last (n + 1))) = 0

/-- **Piecewise criterion for a natural cubic spline.** For `n + 2` real knots and
real data, `s` is a natural cubic spline exactly when the knots are strictly increasing
and there are degree-at-most-three polynomial pieces that agree with `s` on the closed
knot intervals, interpolate the prescribed data at both ends of each piece, match first
and second derivatives at the interior knots, and have zero second derivative at the
outer endpoints. -/
theorem isNaturalCubicSpline_iff {n : ℕ} {t y : Fin (n + 2) → ℝ} {s : ℝ → ℝ} :
    IsNaturalCubicSpline t y s ↔
      StrictMono t ∧
        ∃ p : Fin (n + 1) → ℝ[X],
          (∀ i, (p i).natDegree ≤ 3 ∧
            Set.EqOn s (p i).eval (Set.Icc (t i.castSucc) (t i.succ))) ∧
          (∀ i, (p i).eval (t i.castSucc) = y i.castSucc ∧
            (p i).eval (t i.succ) = y i.succ) ∧
          (∀ i : Fin n, let x := t i.succ.castSucc
            (p i.castSucc).derivative.eval x = (p i.succ).derivative.eval x ∧
            (p i.castSucc).derivative.derivative.eval x = (p i.succ).derivative.derivative.eval x) ∧
          (p 0).derivative.derivative.eval (t 0) = 0 ∧
          (p (Fin.last n)).derivative.derivative.eval (t (Fin.last (n + 1))) = 0 := by
  unfold IsNaturalCubicSpline
  constructor
  · rintro ⟨ht, p, hp, hy, hj, hl, hr⟩
    refine ⟨ht, p, hp, ?_, fun i => (hj i).2, hl, hr⟩
    intro i
    have hle := (ht (Fin.castSucc_lt_succ (i := i))).le
    exact ⟨((hp i).2 ⟨le_rfl, hle⟩).symm.trans (hy i.castSucc),
      ((hp i).2 ⟨hle, le_rfl⟩).symm.trans (hy i.succ)⟩
  · rintro ⟨ht, p, hp, hy, hj, hl, hr⟩
    refine ⟨ht, p, hp, ?_, ?_, hl, hr⟩
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [Fin.succ_last] using
          ((hp (Fin.last n)).2 ⟨(ht Fin.castSucc_lt_succ).le, le_rfl⟩).trans (hy (Fin.last n)).2
      · exact ((hp i).2 ⟨le_rfl, (ht Fin.castSucc_lt_succ).le⟩).trans (hy i).1
    · intro i
      refine ⟨?_, hj i⟩
      simpa only [Fin.succ_castSucc] using (hy i.castSucc).2.trans (hy i.succ).1.symm

end MathlibExt.Interpolation
