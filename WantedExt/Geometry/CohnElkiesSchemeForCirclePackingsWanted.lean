/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Batteries.Util.ProofWanted

noncomputable section

open MeasureTheory

namespace MathlibExt.Geometry.CohnElkiesSchemeForCirclePackingsWanted

/-- The Euclidean plane, with its standard inner product and Lebesgue measure. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The Fourier transform convention used in the Cohn--Elkies linear program:
`f̂(y) = ∫ x, exp(-2 π i ⟪x,y⟫) f(x)`. -/
def planarFourier (f : Plane → ℝ) (y : Plane) : ℂ :=
  ∫ x : Plane,
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (inner ℝ x y : ℂ))) * (f x : ℂ)

/-- First unit-minimal-vector basis vector of the triangular (hexagonal) lattice. -/
def hexBasis₁ : Plane := !₂[1, 0]

/-- Second unit-minimal-vector basis vector of the triangular (hexagonal) lattice. -/
def hexBasis₂ : Plane := !₂[(1 : ℝ) / 2, Real.sqrt 3 / 2]

/-- The unit-minimum triangular lattice of circle centers. -/
def hexagonalLattice : Set Plane :=
  {x | ∃ m n : ℤ, x = (m : ℝ) • hexBasis₁ + (n : ℝ) • hexBasis₂}

/-- The Fourier dual of the triangular lattice.  Integrality of the inner pairing is
the duality condition for the `exp (-2 π i ⟪x,y⟫)` convention above. -/
def dualHexagonalLattice : Set Plane :=
  {y | ∀ x ∈ hexagonalLattice, ∃ k : ℤ, inner ℝ x y = (k : ℝ)}

/-- Sharpness of the Cohn--Elkies bound in the plane, as a statement: there is a continuous radial
`f : Plane → ℝ` whose Fourier transform `planarFourier f` is continuous, real and nonnegative, both
bounded by a constant times `(1 + ‖x‖) ^ (-(2 + δ))` for some `δ > 0`, with `0 < f 0`,
`0 < (planarFourier f 0).re`, `f x ≤ 0` whenever `1 ≤ ‖x‖` and
`f 0 / (4 * (planarFourier f 0).re) = √3 / 6`, vanishing at the nonzero points of
`hexagonalLattice`, and with `planarFourier f` vanishing at the nonzero points of
`dualHexagonalLattice`. -/
def statement : Prop :=
  ∃ f : Plane → ℝ,
      Continuous f ∧
      Continuous (planarFourier f) ∧
      (∃ C_f C_fhat δ : ℝ,
        0 < C_f ∧ 0 < C_fhat ∧ 0 < δ ∧
        ∀ x : Plane,
          |f x| ≤ C_f / (1 + ‖x‖) ^ (2 + δ) ∧
          ‖planarFourier f x‖ ≤ C_fhat / (1 + ‖x‖) ^ (2 + δ)) ∧
      (∀ x y : Plane, ‖x‖ = ‖y‖ → f x = f y) ∧
      0 < f 0 ∧
      0 < (planarFourier f 0).re ∧
      (∀ x : Plane, 1 ≤ ‖x‖ → f x ≤ 0) ∧
      (∀ y : Plane, (planarFourier f y).im = 0 ∧ 0 ≤ (planarFourier f y).re) ∧
      f 0 / (4 * (planarFourier f 0).re) = Real.sqrt 3 / 6 ∧
      (∀ x ∈ hexagonalLattice, x ≠ 0 → f x = 0) ∧
      (∀ y ∈ dualHexagonalLattice, y ≠ 0 → planarFourier f y = 0)

/--
`statement` in full, as a statement: there is `f : Plane → ℝ` such that `f` and `planarFourier f`
are continuous, `|f x| ≤ C_f / (1 + ‖x‖) ^ (2 + δ)` and
`‖planarFourier f x‖ ≤ C_fhat / (1 + ‖x‖) ^ (2 + δ)` for all `x` and some `C_f, C_fhat, δ > 0`, `f`
is radial, `0 < f 0`, `0 < (planarFourier f 0).re`, `f x ≤ 0` whenever `1 ≤ ‖x‖`,
`planarFourier f y` is real and nonnegative for all `y`,
`f 0 / (4 * (planarFourier f 0).re) = √3 / 6`, `f` vanishes at the nonzero points of
`hexagonalLattice` (spanned by `!₂[1, 0]` and `!₂[1 / 2, √3 / 2]`) and `planarFourier f` at the
nonzero points of `dualHexagonalLattice`, where `planarFourier f y = ∫ x, exp (-2πi⟪x, y⟫) f x`.

Cohn and Elkies (2003, Conjecture 7.3; arXiv:math/0110009v3) conjectured: "There exist functions
that satisfy the hypotheses of Theorem 3.2 and solve the sphere packing problem in dimensions 2, 8,
and 24." Cohn (2024, §2, footnote 2; arXiv:2407.14999v1, p. 7) writes: "The linear programming bound
also seems to be sharp in two dimensions, but no proof is known, despite the fact that the
two-dimensional sphere packing problem itself can be solved by elementary means." OpenAI's preprint
"A sharp Fourier certificate for planar circle packing" (OpenAI Math Release, 23 September 2026;
unrefereed) claims in its abstract: "We resolve the planar Cohn–Elkies sharpness conjecture: the
two-point Fourier bound attains the optimal circle-packing density π/(2√3). We construct a radial
Schwartz certificate and prove its global sign conditions using rigorous interval arithmetic and
analytic estimates."

Source: H. Cohn and N. Elkies, New upper bounds on sphere packings I, Ann. of Math. (2) 157(2)
(2003), 689–714, Conjecture 7.3, https://doi.org/10.4007/annals.2003.157.689; H. Cohn, From sphere
packing to Fourier interpolation, Bull. Amer. Math. Soc. (N.S.) 61(1) (2024), §2,
https://doi.org/10.1090/bull/1813; OpenAI, A sharp Fourier certificate for planar circle packing
(preprint, 23 September 2026), abstract,
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf.
-/
theorem_wanted statement_holds : statement

end MathlibExt.Geometry.CohnElkiesSchemeForCirclePackingsWanted
