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

theorem mem_hexagonalLattice_iff (x : Plane) :
    x ∈ hexagonalLattice ↔
      ∃ m n : ℤ, x = (m : ℝ) • hexBasis₁ + (n : ℝ) • hexBasis₂ :=
  Iff.rfl

theorem mem_dualHexagonalLattice_iff (y : Plane) :
    y ∈ dualHexagonalLattice ↔
      ∀ x ∈ hexagonalLattice, ∃ k : ℤ, inner ℝ x y = (k : ℝ) :=
  Iff.rfl

/-- Sharpness of the planar Cohn--Elkies scheme: an admissible radial auxiliary
function with the Cohn--Elkies signs attains the hexagonal center-density bound,
and has the equality-forced zeros on the triangular lattice and its Fourier dual. -/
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
Resolved true: Target: a continuous radial f with decaying f and fhat, f(0)>0, fhat(0)>0, f<=0
for |x|>=1, fhat>=0 real, f(0)/(4fhat(0)) = sqrt3/6, f = 0 on nonzero unit-minimum hexagonal
lattice points and fhat = 0 on nonzero dual points. Lean gives a radial Schwartz f with
fhat(0)=1, f(0)=2/sqrt3 (ratio sqrt3/6), fhat>=0, f<=0 off the unit ball; the lattice and dual
zeros follow from Poisson summation over the unit-minimum lattice (forced equality), not stated
in Lean. Under partial_scope the existing target holds: the Comparator-accepted certificate
(radial Schwartz f, fhat(0)=1, f(0)=2/sqrt3, fhat >= 0, f <= 0 off the unit ball) gives every
clause directly except the lattice and dual zeros, which follow from Poisson summation over the
unit-minimum lattice at equality. This records only the registered targets as externally
resolved. Retained companion definitions are not promoted to proved or wanted assertions; no
external proof was replayed or imported by this migration. Source: OpenAI, A sharp Fourier
certificate for planar circle packing (preprint, Sep 23 2026; family 090),
https://raw.githubusercontent.com/openai/math/main/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf;
Neal McBurnett (nealmcb/openai-math-lean-tooling, independent third party), independent replay
of lean/ComparatorChallenges/PlanarPacking.json / PlanarPacking.lean,
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv;
J. Reilly, Comparator and nanoda replay of the openai/math Lean corpus (Zenodo, Oct 2026),
https://zenodo.org/records/23505836; Post-Cutoff family tracker (read 31 Oct 2026),
https://postcutoff.com/science/openai-math/. Moved from
`OpenConjectures/Geometry/CohnElkiesSchemeForCirclePackings`.
-/
theorem_wanted statement_holds : statement

end MathlibExt.Geometry.CohnElkiesSchemeForCirclePackingsWanted
