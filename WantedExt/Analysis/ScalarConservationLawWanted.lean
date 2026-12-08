/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Integral weak solutions of scalar conservation laws

The integral (distributional) formulation of the Cauchy problem for a scalar
conservation law, and the fact that classical `C¹` solutions satisfy it.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

@[expose] public section

namespace MathlibExt.Analysis.ScalarConservationLawWanted

/-- **Space-time point.** The point of `E (n + 1)` with time coordinate `t` in slot `0`
and space coordinates `x` in slots `1, …, n`: time comes first. -/
noncomputable def spacetimePoint {n : ℕ} (x : E n) (t : ℝ) : E (n + 1) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
    (Fin.cons t ((EuclideanSpace.equiv (Fin n) ℝ) x))

/-- **Space-time test domain.** The set of points of `E (n + 1)` whose time
coordinate (slot `0`) lies strictly below `T`: the set `ℝⁿ × (-∞, T)` with time
first. Test functions supported here are the globally smooth, compactly
supported functions on space-time whose restrictions to `ℝⁿ × [0, T)` form the
test class $C_c^\infty(\mathbb R^n \times [0, T))$; when the time horizon $T$ is positive, they may
be nonzero at time $t = 0$, which is how the integral identity sees the initial data. -/
def spacetimeTestDomain {n : ℕ} (T : ℝ) : Set (E (n + 1)) :=
  {z | z 0 < T}

/-- **Integral weak solution of a scalar conservation law.** Let `T > 0`, let
`F : ℝ → ℝⁿ` be a locally Lipschitz flux function and let `u₀ : ℝⁿ → ℝ` be initial data
with `u₀ ∈ L^∞(ℝⁿ)`. A function `u : ℝⁿ → ℝ → ℝ` with `u ∈ L^∞(ℝⁿ × (0, T))` is
an integral weak solution of the Cauchy problem `∂ₜu + divₓ F(u) = 0` in
`ℝⁿ × (0, T)` with `u(·, 0) = u₀` when, for every test function
`φ ∈ C_c^∞(ℝⁿ × [0, T))`,
`∫₀ᵀ ∫ (u ∂ₜφ + F(u) · ∇ₓφ) dx dt + ∫ u₀ φ(·, 0) dx = 0`.
Space-time is `E (n + 1)` with time first (`spacetimePoint`); test functions are
`IsTestFunctionOn (spacetimeTestDomain T)`, hence possibly nonzero at `t = 0`.
The `LocallyLipschitz F` and `u₀ ∈ L^∞` conditions are standing assumptions on the flux
and the data. Integrals are Lebesgue integrals, taken to be `0`
when the integrand is not integrable.

Sources: L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010,
Section 3.4.1, pp. 137–139; C. M. Dafermos, *Hyperbolic Conservation Laws in
Continuum Physics*, 4th ed., Springer, 2016, Section 4.3 (weak Cauchy problem). -/
def IsIntegralWeakSolution {n : ℕ} (T : ℝ) (F : ℝ → E n) (u₀ : E n → ℝ)
    (u : E n → ℝ → ℝ) : Prop :=
  LocallyLipschitz F ∧
    MemLp u₀ ∞ volume ∧
    MemLp (Function.uncurry u) ∞ (volume.prod (volume.restrict (Ioo 0 T))) ∧
    ∀ φ : E (n + 1) → ℝ, IsTestFunctionOn (spacetimeTestDomain T) φ →
      (∫ t in Ioo 0 T, ∫ x,
        (u x t * partialDeriv 0 φ (spacetimePoint x t) +
          ∑ i, F (u x t) i * partialDeriv i.succ φ (spacetimePoint x t))) +
        ∫ x, u₀ x * φ (spacetimePoint x 0) = 0

/-- **Classical `C¹` solution of a scalar conservation law.** With data as in
`IsIntegralWeakSolution`, `u` is a classical `C¹` solution when it is `C¹` on
the half-open cylinder `ℝⁿ × [0, T)` (up to the initial boundary, with no
regularity imposed at `T`), has differentiable spatial flux components and
satisfies `∂ₜu + divₓ F(u) = 0` at every point of `ℝⁿ × (0, T)`, attains the
initial data `u(·, 0) = u₀`, and lies in `L^∞(ℝⁿ × (0, T))`.

Sources: L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010,
Section 3.4.1, pp. 137–139; C. M. Dafermos, *Hyperbolic Conservation Laws in
Continuum Physics*, 4th ed., Springer, 2016, Section 4.1 (classical Cauchy
problem), pp. 77–80. -/
def IsClassicalC1Solution {n : ℕ} (T : ℝ) (F : ℝ → E n) (u₀ : E n → ℝ)
    (u : E n → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry u) (univ ×ˢ Ico 0 T) ∧
    (∀ (x : E n) (t : ℝ), t ∈ Ioo (0 : ℝ) T →
      (∀ i, DifferentiableAt ℝ (fun y => F (u y t) i) x) ∧
        deriv (fun s => u x s) t + ∑ i, partialDeriv i (fun y => F (u y t) i) x = 0) ∧
    (∀ x, u x 0 = u₀ x) ∧
    MemLp (Function.uncurry u) ∞ (volume.prod (volume.restrict (Ioo 0 T)))

/-- **Classical solutions are integral weak solutions.** Let `n ≥ 1`, `T > 0`, let
`F : ℝ → ℝⁿ` be `C¹` and let `u₀ ∈ L^∞(ℝⁿ)`. Every classical `C¹` solution of the
Cauchy problem `∂ₜu + divₓ F(u) = 0`, `u(·, 0) = u₀` is an integral weak solution,
by integration by parts.

Sources: L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010,
Section 3.4.1, pp. 137–139; C. M. Dafermos, *Hyperbolic Conservation Laws in
Continuum Physics*, 4th ed., Springer, 2016, Section 4.1 (classical Cauchy
problem), pp. 77–80; Section 4.3 (weak Cauchy problem). -/
theorem_wanted classical_C1_solution_is_integral_weak_solution {n : ℕ} (hn : 1 ≤ n)
    {T : ℝ} (hT : 0 < T) {F : ℝ → E n} (hF : ContDiff ℝ 1 F)
    {u₀ : E n → ℝ} (hu₀ : MemLp u₀ ∞ volume) {u : E n → ℝ → ℝ}
    (hu : IsClassicalC1Solution T F u₀ u) : IsIntegralWeakSolution T F u₀ u

end MathlibExt.Analysis.ScalarConservationLawWanted
