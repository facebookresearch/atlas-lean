/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! # Coefficient profiles for fractional singularities -/

namespace WantedExt.Combinatorics.FractionalSingularityCoefficientProfiles

/-- **Coefficient profiles for fractional singularities.**
On the domain `(0 < λ < 1 ∧ x > 0) ∨ (1 < λ < 2 ∧ x ∈ ℝ)`, the complex-valued
profile is `S_λ(x) = (2π)⁻¹ ∫ t ∈ ℝ, exp(it - x(it)^λ) dt` in the first range
and `S_λ(x) = (2π)⁻¹ ∫ t ∈ ℝ, exp((it)^λ - xit) dt` in the second range.
These are Lebesgue-Bochner integrals after parametrizing the upward imaginary axis
by `w = it`, so `dw = i dt` cancels the `i` in `(2πi)⁻¹`.
Powers are principal complex powers, with `0^λ = 0` on both parameter ranges.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*,
1st ed., Cambridge University Press, 2009, §IX.11.2, Eq. (102), first branch,
and Theorem IX.16(i)–(ii), Eqs. (103)–(104), printed p. 709; the rescaled
integrals before the termwise expansions, printed p. 710,
<https://ac.cs.princeton.edu/home/AC.pdf>;
[author errata, printed pp. 708–709](https://ac.cs.princeton.edu/errata). -/
public def_wanted coefficientProfile :
    let D : Set (ℝ × ℝ) :=
      {p | (0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2) ∨ (1 < p.1 ∧ p.1 < 2)}
    let w : ℝ → ℂ := fun t => Complex.I * (t : ℂ)
    {S : D → ℂ //
      (∀ p : D, p.val.1 < 1 →
        S p = (2 * (Real.pi : ℂ))⁻¹ *
          ∫ t : ℝ, Complex.exp
            (w t - (p.val.2 : ℂ) * Complex.cpow (w t) (p.val.1 : ℂ))) ∧
      (∀ p : D, 1 < p.val.1 →
        S p = (2 * (Real.pi : ℂ))⁻¹ *
          ∫ t : ℝ, Complex.exp
            (Complex.cpow (w t) (p.val.1 : ℂ) - (p.val.2 : ℂ) * w t))}

end WantedExt.Combinatorics.FractionalSingularityCoefficientProfiles
