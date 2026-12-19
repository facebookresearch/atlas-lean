/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import WantedExt.Biology.MeanAgeSystemWanted

/-! # Transit time and mean age at equilibrium -/

namespace WantedExt.Biology.Biophysics.TransitTimeMeanAgeEquilibriumWanted

open Matrix MeasureTheory Set
open scoped BigOperators Matrix.Norms.Operator
open WantedExt.Biology.MeanAgeSystemWanted

/-- In an autonomous compartmental system `x' = B *ᵥ x + s`, assume `s` is nonzero and
nonnegative, `B` has strictly negative diagonal, nonnegative off-diagonal entries and
nonpositive column sums, and every complex eigenvalue of `B` has strictly negative real part.
The diagonal and column-sum conditions `_hdiag` and `_hcol` are part of the source's definition
of a compartmental matrix. For the stated input `s`, the conclusions need only the off-diagonal
sign condition and stability of `B`.
The equilibrium stock `xStar = -(B⁻¹ *ᵥ s)` is the unique zero of the mass vector field, and
the matrix exponential of `t • B` decays exponentially in operator norm for `t ≥ 0`.

The mean remaining time `r i` of a particle entering pool `i` is the integral of its survival
probability, the sum of column `i` of the matrix exponential over positive times. At equilibrium,
the age-`a` density is the matrix exponential of `a • B` applied to the input rate `s`.
The transit time `R` is the mean age of the outgoing density (using the column deficits of `B`
as loss rates). The mean age `M` of the stock is the stock-weighted mean of the pool ages.
An empty pool contributes zero: the individual pool age uses Lean's total division, and its
stock weight is zero. The input and stock weights `β` and `η` are nonnegative and sum to one.

Then `r i` is minus the sum of column `i` of `B⁻¹`, `R` and `M` are the averages of `r`
under `β` and `η`, respectively, and `R` is total equilibrium stock divided by total input.
The exit flux equals the total input and is positive.

Source: M. Rasmussen et al., “Transit times and mean ages for nonautonomous and autonomous
compartmental systems”, *Journal of Mathematical Biology* 73 (2016), 1379–1398, §2,
Eqs. (1)–(5) and Example 1; §5, Eqs. (13)–(14) and Theorem 2 for the age densities and pool
mean ages; and Proposition 1 for the autonomous `R` and `M`,
https://doi.org/10.1007/s00285-016-0990-8. The source does not state the stationary age density
`exp (a • B)` applied to `s`, the time-independent solution of (13)–(14). It uses first-step
analysis for the survival-time mean and does not prove the survival-integral formulation or
the explicit integrability and normalization clauses in this generality. -/
public theorem_wanted transitTime_meanAge_at_equilibrium {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (s : Fin d → ℝ) (hs : s ≠ 0) (hsNonneg : ∀ i, 0 ≤ s i) (_hdiag : ∀ i, B i i < 0)
    (hoffdiag : ∀ i j, i ≠ j → 0 ≤ B i j) (_hcol : ∀ j, ∑ i, B i j ≤ 0)
    (hstable : ∀ z ∈ spectrum ℂ (B.map (algebraMap ℝ ℂ)), z.re < 0) :
    let flow (t : ℝ) := NormedSpace.exp (t • B)
    let xStar := -(B⁻¹ *ᵥ s)
    let totalIn : ℝ := ∑ i, s i
    let totalStock : ℝ := ∑ i, xStar i
    let β (i : Fin d) := s i / totalIn
    let η (i : Fin d) := xStar i / totalStock
    let p (i : Fin d) (a _t : ℝ) := (flow a *ᵥ s) i
    let r (i : Fin d) := ∫ a in Ioi 0, ∑ j, flow a j i
    let R := transitTime (fun _ ↦ B) p 0
    let M := ∑ i, η i * meanAge p (fun _ ↦ xStar) 0 i
    (∀ x, B *ᵥ x + s = 0 ↔ x = xStar) ∧
      (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t ≥ 0, ‖flow t‖ ≤ C * Real.exp (-c * t)) ∧
      0 < totalIn ∧ 0 < totalStock ∧
      ((∀ i, 0 ≤ β i) ∧ (∑ i, β i) = 1) ∧
      ((∀ i, 0 ≤ η i) ∧ (∑ i, η i) = 1) ∧
      (∀ i, (∀ a ≥ 0, 0 ≤ p i a 0) ∧ IntegrableOn (fun a ↦ p i a 0) (Ioi 0) ∧
        IntegrableOn (fun a ↦ a * p i a 0) (Ioi 0) ∧ (∫ a in Ioi 0, p i a 0) = xStar i) ∧
      (∫ a in Ioi 0, exitDensity (fun _ ↦ B) p a 0) = totalIn ∧
      (∀ i, IntegrableOn (fun a ↦ ∑ j, flow a j i) (Ioi 0) ∧ r i = -(∑ j, B⁻¹ j i)) ∧
      R = (∑ i, r i * β i) ∧ M = (∑ i, r i * η i) ∧ R = totalStock / totalIn

end WantedExt.Biology.Biophysics.TransitTimeMeanAgeEquilibriumWanted
