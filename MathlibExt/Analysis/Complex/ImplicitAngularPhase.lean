/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Implicit angular phase at a smooth pole

A specified local holomorphic branch expresses the last coordinate of a pole hypersurface
in terms of the others. The normalized angular phase is a germ at zero in the remaining
exponential coordinates. No criticality or saddle-point estimate is part of the definition.
-/

public section

namespace MathlibExt.AnalyticCombinatorics

open Filter Topology SeveralComplexVariables
open scoped BigOperators

/-- A function `g` holomorphic at `w`, with `g w = a` and `q (z, g z) = 0` for `z` near `w`.
All coordinates of `(w, a)` are nonzero, and the last partial derivative of the polynomial
`q` is nonzero there. This predicate specifies a branch rather than choosing one; only the
local equation is required, not a global reducedness condition.

Source: Pemantle, Wilson and Melczer, *Analytic Combinatorics in Several Variables*, expanded
second edition (2024), §8.4.1, local parametrization preceding (8.6), p. 254,
https://acsvproject.com/PemantleWilsonMelczer23.pdf. -/
structure IsSmoothLastBranch {n : ℕ} (q : MvPolynomial (Fin (n + 1)) ℂ) (w : Fin n → ℂ)
    (a : ℂ) (g : (Fin n → ℂ) → ℂ) : Prop where
  /-- The nonpivot coordinates of the point lie in the complex torus. -/
  base_ne_zero : ∀ j, w j ≠ 0
  /-- The pivot coordinate, which normalizes the logarithm, is nonzero. -/
  pivot_ne_zero : a ≠ 0
  /-- The specified branch is holomorphic at the nonpivot coordinates. -/
  analyticAt : AnalyticAt ℂ g w
  /-- The graph of the branch passes through the specified point. -/
  value_eq : g w = a
  /-- On a neighborhood of the nonpivot point, the graph is in the zero set of `q`. -/
  eventually_eval_eq_zero : ∀ᶠ z in 𝓝 w, MvPolynomial.eval (Fin.snoc z (g z)) q = 0
  /-- The last partial derivative selects a locally valid pivot. -/
  pivot_derivative_ne_zero :
    MvPolynomial.eval (Fin.snoc w a) (MvPolynomial.pderiv (Fin.last n) q) ≠ 0

private noncomputable def angularCoordinates {n : ℕ} (w θ : Fin n → ℂ) : Fin n → ℂ :=
  fun j ↦ w j * Complex.exp (Complex.I * θ j)

private theorem analyticAt_angularCoordinates {n : ℕ} (w : Fin n → ℂ) :
    AnalyticAt ℂ (angularCoordinates w) 0 := by
  apply AnalyticAt.pi
  intro j
  have hj : AnalyticAt ℂ (fun θ : Fin n → ℂ ↦ θ j) 0 :=
    (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt 0
  exact analyticAt_const.mul (analyticAt_const.mul hj).cexp'

private theorem angularCoordinates_zero {n : ℕ} (w : Fin n → ℂ) : angularCoordinates w 0 = w := by
  ext j
  simp [angularCoordinates]

private noncomputable def phaseValue {n : ℕ} (w : Fin n → ℂ) (a : ℂ)
    (g : (Fin n → ℂ) → ℂ) (u : Fin n → ℝ) (v : ℝ) (θ : Fin n → ℂ) : ℂ :=
  Complex.log (g (angularCoordinates w θ) / a) +
    Complex.I * ∑ j, ((u j / v : ℝ) : ℂ) * θ j

private theorem analyticAt_phaseValue {n : ℕ} {q : MvPolynomial (Fin (n + 1)) ℂ}
    {w : Fin n → ℂ} {a : ℂ} {g : (Fin n → ℂ) → ℂ} (h : IsSmoothLastBranch q w a g)
    (u : Fin n → ℝ) (v : ℝ) : AnalyticAt ℂ (phaseValue w a g u v) 0 := by
  have hg : AnalyticAt ℂ (fun θ ↦ g (angularCoordinates w θ)) 0 :=
    h.analyticAt.comp_of_eq (analyticAt_angularCoordinates w) (angularCoordinates_zero w)
  have hr : AnalyticAt ℂ (fun θ ↦ g (angularCoordinates w θ) / a) 0 :=
    hg.div analyticAt_const h.pivot_ne_zero
  have hslit : g (angularCoordinates w 0) / a ∈ Complex.slitPlane := by
    rw [angularCoordinates_zero, h.value_eq, div_self h.pivot_ne_zero]
    exact Complex.one_mem_slitPlane
  have hs : AnalyticAt ℂ (fun θ : Fin n → ℂ ↦ ∑ j, ((u j / v : ℝ) : ℂ) * θ j) 0 := by
    apply Finset.analyticAt_fun_sum
    intro j _
    exact analyticAt_const.mul
      ((ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt 0)
  exact (hr.clog hslit).add (analyticAt_const.mul hs)

/-- **Implicit angular phase.** The normalized phase at a smooth pole, as a holomorphic germ
at zero. For the pole with nonpivot coordinates `w` and pivot coordinate `a`, the local branch
`g` satisfies `IsSmoothLastBranch q w a g`. The direction has nonpivot coordinates `u` and
pivot coordinate `v`. For nonpivot angles `θ` in `ℂⁿ`, the phase is the principal logarithm of
`g(w exp(i θ)) / a` plus `i ∑ j, (u j / v) θ j`. The quotient in the logarithm is one at
`θ = 0`, so the principal logarithm gives the local branch with value zero there.
The hypothesis `_hv` keeps the direction ratios mathematically defined, even though real
division in Lean is total. No critical-point condition is needed just to define the germ.

Source: Pemantle, Wilson and Melczer (2024), §8.4.1, (8.6) and the normalized formula in
Lemma 8.22, p. 256, https://acsvproject.com/PemantleWilsonMelczer23.pdf. -/
noncomputable def implicitAngularPhase {n : ℕ} {q : MvPolynomial (Fin (n + 1)) ℂ}
    {w : Fin n → ℂ} {a : ℂ} {g : (Fin n → ℂ) → ℂ} (h : IsSmoothLastBranch q w a g)
    (u : Fin n → ℝ) (v : ℝ) (_hv : v ≠ 0) : holomorphicGerms n :=
  holomorphicGerms.ofAnalyticAt (phaseValue w a g u v) (analyticAt_phaseValue h u v)

/-- The underlying germ is represented by the logarithmic phase in exponential coordinates.

Source: Pemantle, Wilson and Melczer (2024), Lemma 8.22, p. 256,
https://acsvproject.com/PemantleWilsonMelczer23.pdf. -/
theorem coe_implicitAngularPhase {n : ℕ} {q : MvPolynomial (Fin (n + 1)) ℂ}
    {w : Fin n → ℂ} {a : ℂ} {g : (Fin n → ℂ) → ℂ} (h : IsSmoothLastBranch q w a g)
    (u : Fin n → ℝ) (v : ℝ) (_hv : v ≠ 0) :
    (implicitAngularPhase h u v _hv : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) =
      ((fun θ : Fin n → ℂ ↦ Complex.log (g (fun j ↦ w j * Complex.exp (Complex.I * θ j)) / a) +
        Complex.I * ∑ j, ((u j / v : ℝ) : ℂ) * θ j) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) := by
  unfold implicitAngularPhase
  rw [holomorphicGerms.coe_ofAnalyticAt]
  rfl

/-- The implicit angular phase vanishes at the origin. The logarithm has argument one and
all terms in the angular linear correction vanish.

Source: Derived here from the defining normalization in Pemantle, Wilson and Melczer (2024),
Lemma 8.22, p. 256, https://acsvproject.com/PemantleWilsonMelczer23.pdf. -/
@[simp]
theorem evalAtZero_implicitAngularPhase {n : ℕ} {q : MvPolynomial (Fin (n + 1)) ℂ}
    {w : Fin n → ℂ} {a : ℂ} {g : (Fin n → ℂ) → ℂ} (h : IsSmoothLastBranch q w a g)
    (u : Fin n → ℝ) (v : ℝ) (_hv : v ≠ 0) :
    holomorphicGerms.evalAtZero (implicitAngularPhase h u v _hv) = 0 := by
  simp [implicitAngularPhase, phaseValue, angularCoordinates_zero, h.value_eq, h.pivot_ne_zero]

end MathlibExt.AnalyticCombinatorics
