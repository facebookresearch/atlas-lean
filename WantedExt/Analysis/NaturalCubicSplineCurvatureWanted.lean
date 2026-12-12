/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Interpolation.NaturalCubicSpline
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The natural cubic spline minimizes curvature (wanted)

A natural cubic spline has the least integral of the squared second derivative
among twice continuously differentiable interpolants of the same knot data.
-/

@[expose] public section

namespace MathlibExt.Interpolation

/-- **The natural cubic spline minimizes curvature.** If `f` is twice continuously
differentiable on the closed interval from the first to the last knot and `s` is
a natural cubic spline interpolating `f` at the strictly increasing knots `t`,
then the integral of the squared second derivative of `s` is at most that of `f`.
Both second derivatives are taken within this interval, so the endpoint derivatives
are one-sided and no regularity outside the interval is required.

Source: D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of
Mathematics, University of Maryland, version of 4 January 2021, Section 3.10.2,
Theorem 3.22 and its proof, https://www.math.umd.edu/~dlevy/resources/notes.pdf. -/
theorem_wanted integral_sq_iteratedDerivWithin_le_of_isNaturalCubicSpline
    {n : ℕ} {t : Fin (n + 2) → ℝ} {f s : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc (t 0) (t (Fin.last (n + 1)))))
    (hs : IsNaturalCubicSpline t (fun j => f (t j)) s) :
    (∫ x in (t 0)..(t (Fin.last (n + 1))),
      (iteratedDerivWithin 2 s (Set.Icc (t 0) (t (Fin.last (n + 1)))) x) ^ 2) ≤
    ∫ x in (t 0)..(t (Fin.last (n + 1))),
      (iteratedDerivWithin 2 f (Set.Icc (t 0) (t (Fin.last (n + 1)))) x) ^ 2

end MathlibExt.Interpolation
