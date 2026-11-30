/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Entire solutions of u₁₁u₂₂ = 1 need not be quadratic (AimPL nonlinear PDE, Problem 1.45)

AimPL Nonlinear PDEs in real and complex geometry, Problem 1.45 (Xiangwen Zhang): let `u : ℝ² → ℝ`
be a solution of `u₁₁ u₂₂ = 1`. If `u(x) ≤ C(1 + |x|²)`, then `u` must be quadratic. Can the growth
condition be removed? If one considers instead solutions `u : Ω → ℝ` for `Ω ⊆ ℝ²` convex and
bounded, with Dirichlet boundary conditions, can one obtain a `C²` boundary estimate?
-/

module

public import MathlibExt.Analysis.PDE.NonQuadraticEntireU11U22
