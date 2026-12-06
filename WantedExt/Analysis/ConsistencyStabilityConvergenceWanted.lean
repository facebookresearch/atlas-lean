/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Module.FiniteDimension

open Filter Topology
open scoped Asymptotics

/-- For finite-dimensional normed spaces, the solution error is the inverse applied to the
residual and is bounded by the inverse operator norm times the residual norm. Uniformly
bounded inverse norms therefore transfer consistency to convergence and preserve every
real power order of consistency as the positive mesh parameter tends to zero.

The spaces may depend on the mesh parameter. The scalar field is complete and nontrivially
normed (in particular, it may be real or complex), so finite-dimensional linear equivalences
have continuous inverses. Residual norms are taken in the data spaces and solution-error
norms in the solution spaces.

Sources: D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*,
2017–2018 version (22 March 2018), Chapter 2, Section 3 and Theorem 2.7;
B. Seibold, *18.336 Numerical Methods for Partial Differential Equations*, MIT, spring 2009,
lecture 6, “Errors, Consistency, Stability”. -/
theorem_wanted consistency_stability_imply_convergence
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (X Y : ℝ → Type*)
    [∀ h, NormedAddCommGroup (X h)] [∀ h, NormedAddCommGroup (Y h)]
    [∀ h, NormedSpace 𝕜 (X h)] [∀ h, NormedSpace 𝕜 (Y h)]
    [∀ h, FiniteDimensional 𝕜 (X h)] [∀ h, FiniteDimensional 𝕜 (Y h)]
    (L : ∀ h, X h ≃ₗ[𝕜] Y h) (f : ∀ h, Y h) (U : ∀ h, X h) :
    let inverse : ∀ h, Y h →L[𝕜] X h :=
      fun h => (L h).toContinuousLinearEquiv.symm.toContinuousLinearMap
    let u : ∀ h, X h := fun h => (L h).symm (f h)
    let residual : ℝ → ℝ := fun h => ‖L h (U h) - f h‖
    let error : ℝ → ℝ := fun h => ‖U h - u h‖
    (∀ h, U h - u h = inverse h (L h (U h) - f h) ∧
      error h ≤ ‖inverse h‖ * residual h) ∧
    ((∃ C : ℝ, ∀ h : ℝ, 0 < h → ‖inverse h‖ ≤ C) →
      (Tendsto residual (𝓝[>] 0) (𝓝 0) → Tendsto error (𝓝[>] 0) (𝓝 0)) ∧
      (∀ p : ℝ, residual =O[𝓝[>] 0] (fun h : ℝ => h ^ p) →
        error =O[𝓝[>] 0] (fun h : ℝ => h ^ p)))
