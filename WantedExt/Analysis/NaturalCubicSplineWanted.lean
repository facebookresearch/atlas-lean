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
# Existence and uniqueness of the natural cubic spline (wanted)

For strictly increasing knots `t₀ < ⋯ < tₙ` and real data `yᵢ` there is a natural cubic
spline (`MathlibExt.Interpolation.IsNaturalCubicSpline`) interpolating the data, and any two
agree on the outer knot interval `[t₀, tₙ]`.

## References

* Doron Levy, *Introduction to Numerical Analysis*, lecture notes, Department of
  Mathematics, University of Maryland, January 4, 2021, §3.10.1: the derivation of the
  pieces from (3.55), the system (3.56) with the natural end conditions (3.57), and the
  remark that its matrix is strictly diagonally dominant and therefore invertible.
  https://www.math.umd.edu/~dlevy/resources/notes.pdf
-/

@[expose] public section

namespace MathlibExt.Interpolation

/-- **Existence and uniqueness of the natural cubic spline.** For `n + 2` strictly increasing
real knots `t` and real data `y`, there is a natural cubic spline `s` with knots `t` that takes
the value `y j` at each knot `t j`, and any two such splines agree on the outer knot interval
`[t 0, t (Fin.last (n + 1))]`. Off that interval nothing is required of a spline, so nothing
more can be unique.

Source: D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of
Mathematics, University of Maryland, version of 4 January 2021, Section 3.10.1: the
derivation of the pieces from (3.55), the system (3.56) with the natural end conditions
(3.57), and the remark that its matrix is strictly diagonally dominant and therefore
invertible, https://www.math.umd.edu/~dlevy/resources/notes.pdf. -/
theorem_wanted exists_isNaturalCubicSpline_and_eqOn {n : ℕ} {t y : Fin (n + 2) → ℝ}
    (ht : StrictMono t) :
    (∃ s : ℝ → ℝ, IsNaturalCubicSpline t y s) ∧
      ∀ s₁ s₂ : ℝ → ℝ, IsNaturalCubicSpline t y s₁ → IsNaturalCubicSpline t y s₂ →
        Set.EqOn s₁ s₂ (Set.Icc (t 0) (t (Fin.last (n + 1))))

end MathlibExt.Interpolation
