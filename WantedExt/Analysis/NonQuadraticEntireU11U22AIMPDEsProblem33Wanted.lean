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

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import MathlibExt.Analysis.PDE.NonQuadraticEntireU11U22

@[expose] public section

namespace MathlibExt.Analysis.NonQuadraticEntireU11U22AIMPDEsProblem33Wanted

/-!
Source: AimPL: Nonlinear PDEs in real and complex geometry, Section 1 (Monge-Ampère equations),
https://aimpl.org/nonlinpdegeom/1/, Problem 1.45 (Xiangwen Zhang). UnsolvedMath record UM-20002421
(`AIM-PDES-0033`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`u₁₁` and `u₂₂` are the second derivatives of the coordinate slices of `u : ℝ × ℝ → ℝ`. Mooney and
Savin study `(u₁₁u₂₂)^{1/2} = 1` for `u` convex along coordinate lines (their equation (1), elliptic
on that class), so the claim keeps that condition (`u₁₁ > 0`, which with `u₁₁u₂₂ = 1` gives `u₂₂ >
0`); smooth `u`; quadratic means a polynomial of degree at most two in `(x₁, x₂)`. The growth
question is the claim that every entire solution is quadratic; its refutation is Mooney and Savin's
Theorem 1.7. The second question (a `C²` boundary estimate on bounded convex domains, data
unspecified; Mooney and Savin's Remark 1.6 calls the boundary `C²` estimate tricky even in two
dimensions) is not formalized.
-/

open scoped ContDiff

end MathlibExt.Analysis.NonQuadraticEntireU11U22AIMPDEsProblem33Wanted
