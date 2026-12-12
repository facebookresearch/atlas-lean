/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Prüfer coordinates of a nonzero solution

The radius and anchored continuous phase of the state `(u, p u')` of a `C²`
solution, nontrivial on `[a, b]`, of a Sturm–Liouville equation.
-/

open Set

@[expose] public section

namespace MathlibExt.Analysis.PruferCoordinatesWanted

/-- **Prüfer coordinates of a nonzero solution.** Fix `a < b`, real functions
`p ∈ C¹[a, b]` and `q, r ∈ C[a, b]` with `p, r > 0` on `[a, b]`, and `λ ∈ ℝ`.
Let `u : ℝ → ℝ` be `C²` on `[a, b]` and nontrivial there (nonzero at some point
of `[a, b]`), satisfying `-(p u')' + q u = λ r u` on the interior `(a, b)`,
with every derivative taken within `[a, b]`. Given a base point `c ∈ [a, b]`
and a compatible angle `θ₀` with `u c = ρ c * sin θ₀` and
`p c * u' c = ρ c * cos θ₀` for `ρ c = √(u c ^ 2 + (p c * u' c) ^ 2)`, the
Prüfer coordinates are the pair `(ρ, θ)` of real functions on `[a, b]` with,
for all `x ∈ [a, b]`, `u x = ρ x * sin (θ x)`,
`p x * u' x = ρ x * cos (θ x)`,
`ρ x = √(u x ^ 2 + (p x * u' x) ^ 2) > 0`, `θ` continuous on `[a, b]`, and
`θ c = θ₀`: the continuous angle is selected by fixing the compatible value
`θ₀` at `c`, rather than resetting it to a principal angle at every point.

Source: Gerald Teschl, _Ordinary Differential Equations and Dynamical Systems_,
AMS Graduate Studies in Mathematics 140, §5.5, pp. 166–167, (5.81)–(5.84) and
the choice of a continuous representative; §5.3, p. 153, (5.43)–(5.45)
(https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=177). -/
public def_wanted pruferCoordinates {a b : ℝ} {p q r u : ℝ → ℝ} {lam : ℝ}
    (hab : a < b)
    (hp : ContDiffOn ℝ 1 p (Icc a b))
    (hq : ContinuousOn q (Icc a b))
    (hr : ContinuousOn r (Icc a b))
    (hppos : ∀ x ∈ Icc a b, 0 < p x)
    (hrpos : ∀ x ∈ Icc a b, 0 < r x)
    (hu : ContDiffOn ℝ 2 u (Icc a b))
    (hne : ∃ x ∈ Icc a b, u x ≠ 0)
    (hODE : ∀ x ∈ Ioo a b,
      -(derivWithin (fun x => p x * derivWithin u (Icc a b) x) (Icc a b) x)
        + q x * u x = lam * r x * u x)
    (c : ℝ) (hc : c ∈ Icc a b) (theta0 : ℝ)
    (hcompat_sin : u c
      = Real.sqrt (u c ^ 2 + (p c * derivWithin u (Icc a b) c) ^ 2)
        * Real.sin theta0)
    (hcompat_cos : p c * derivWithin u (Icc a b) c
      = Real.sqrt (u c ^ 2 + (p c * derivWithin u (Icc a b) c) ^ 2)
        * Real.cos theta0) :
    {ρθ : (ℝ → ℝ) × (ℝ → ℝ) //
      (∀ x ∈ Icc a b, u x = ρθ.1 x * Real.sin (ρθ.2 x)) ∧
      (∀ x ∈ Icc a b,
        p x * derivWithin u (Icc a b) x = ρθ.1 x * Real.cos (ρθ.2 x)) ∧
      (∀ x ∈ Icc a b,
        ρθ.1 x
          = Real.sqrt (u x ^ 2 + (p x * derivWithin u (Icc a b) x) ^ 2)) ∧
      (∀ x ∈ Icc a b, 0 < ρθ.1 x) ∧
      ContinuousOn ρθ.2 (Icc a b) ∧
      ρθ.2 c = theta0}

end MathlibExt.Analysis.PruferCoordinatesWanted
