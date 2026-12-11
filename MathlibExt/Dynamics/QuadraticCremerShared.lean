/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Quadratic polynomials with an indifferent fixed point: Julia sets and Cremer parameters

The quadratic polynomial `P_α(z) = z² + e^{2πiα} z`, its filled Julia set and Julia set, and Cremer
parameters, shared by the statements of Milnor's problems on local connectivity (Problems 5 and 9).
These definitions were moved unchanged out of
`WantedExt/Dynamics/CremerCriticalPointAccessibleAMR52Problem0030Wanted.lean`, so that proved
libraries can use them.

The Julia set of `P_α` is the boundary of its filled Julia set (bounded orbits). `0` is a Cremer
point when `α` is irrational and `P_α` is not linearizable at `0` (no holomorphic `φ` on a disc with
`φ 0 = 0`, `φ' 0 = 1`, `P_α ∘ φ = φ ∘ (z ↦ e^{2πiα} z)`).

Source: J. Milnor (ed.), Problems in holomorphic dynamics (Stony Brook, 1992), arXiv:math/9205209,
Problems on local connectivity, Problems 5 and 9,
https://www.math.stonybrook.edu/open-problems-dynamical-systems. UnsolvedMath records UM-05300030
and UM-05300034, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Dynamics.CremerCriticalPointAccessibleAMR52Problem0030Wanted

open Complex

/-- The multiplier `λ = e^{2πiα}` of the fixed point `0`. -/
noncomputable def multiplier (α : ℝ) : ℂ :=
  exp (2 * Real.pi * I * α)

/-- The quadratic polynomial `P_α(z) = z ^ 2 + e^{2πiα} z`, with a fixed point at `0` of
multiplier `e^{2πiα}`. -/
noncomputable def quadMap (α : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 + multiplier α * z

/-- The filled Julia set of `P_α`: the points whose forward orbit is bounded. -/
def filledJuliaSet (α : ℝ) : Set ℂ :=
  {z | ∃ R : ℝ, ∀ k : ℕ, ‖(quadMap α)^[k] z‖ ≤ R}

/-- The Julia set of `P_α`: the boundary of its filled Julia set. -/
noncomputable def juliaSet (α : ℝ) : Set ℂ :=
  frontier (filledJuliaSet α)

/-- `0` is a Cremer point of `P_α`: `α` is irrational and `P_α` is not linearizable at `0`, that is,
there is no holomorphic `φ` on a disc around `0` with `φ 0 = 0`, `φ' 0 = 1` and
`P_α (φ z) = φ (λ z)`. -/
def IsCremer (α : ℝ) : Prop :=
  Irrational α ∧ ¬ ∃ (φ : ℂ → ℂ) (r : ℝ), 0 < r ∧ DifferentiableOn ℂ φ (Metric.ball 0 r) ∧
    φ 0 = 0 ∧ deriv φ 0 = 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) r, quadMap α (φ z) = φ (multiplier α * z)

end MathlibExt.Dynamics.CremerCriticalPointAccessibleAMR52Problem0030Wanted
