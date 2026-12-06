/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public noncomputable section

namespace WantedExt.Biology.AlleeTwoPatchAttractorsWanted

open Filter MeasureTheory Set Topology

/-- The Ricker map with a strong Allee effect, `f(x) = x * exp (r * (1 - x / K) * (x / A - 1))`,
defined for every real `x`. -/
def alleeMap (r A K x : ℝ) : ℝ :=
  x * Real.exp (r * (1 - x / K) * (x / A - 1))

/-- Reproduction by the Allee map `f = alleeMap r A K` in each patch, followed by symmetric
dispersal of a fraction `d` between the two patches:
`(x, y) ↦ ((1 - d) * f x + d * f y, d * f x + (1 - d) * f y)`. -/
def coupledMap (r A K d : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - d) * alleeMap r A K z.1 + d * alleeMap r A K z.2,
    d * alleeMap r A K z.1 + (1 - d) * alleeMap r A K z.2)

/-- The population state space, the closed nonnegative quadrant `[0, ∞) × [0, ∞)`. -/
def quadrant : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0

/-- For `j = 0, …, n + 2`: the points `(0, 0)`, `(0, p)`, `(p, 0)`, then `(p, f^k(p))` for
`k = 0, …, n - 1`, where `f = alleeMap r A K`. For `p` on a positive cycle of `f` of period
`n`, these represent extinction, the two one-patch cycles and the `n` relative phases of the
cycle in both patches. -/
def uncoupledRepresentative (r A K p : ℝ) (n : ℕ) (j : Fin (n + 3)) : ℝ × ℝ :=
  if j.val = 0 then (0, 0)
  else if j.val = 1 then (0, p)
  else if j.val = 2 then (p, 0)
  else (p, (alleeMap r A K)^[j.val - 3] p)

/-- The matrix of the derivative of the minimal-period return map in the coordinate basis. -/
def returnMatrix (G : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let L := fderiv ℝ (G^[Function.minimalPeriod G z]) z
  !![(L (1, 0)).1, (L (0, 1)).1; (L (1, 0)).2, (L (0, 1)).2]

/-- A periodic orbit whose return-map eigenvalues all have modulus strictly less than one. -/
def IsLinearlyStableCycle (G : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : Prop :=
  z ∈ Function.periodicPts G ∧
    DifferentiableAt ℝ (G^[Function.minimalPeriod G z]) z ∧
    ∀ μ ∈ spectrum ℂ ((returnMatrix G z).map Complex.ofReal), ‖μ‖ < 1

/-- A periodic orbit with a return-map eigenvalue of modulus strictly greater than one. -/
def IsLinearlyUnstableCycle (G : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : Prop :=
  z ∈ Function.periodicPts G ∧
    DifferentiableAt ℝ (G^[Function.minimalPeriod G z]) z ∧
    ∃ μ ∈ spectrum ℂ ((returnMatrix G z).map Complex.ofReal), 1 < ‖μ‖

/-- **Attractors of two weakly coupled Allee patches.** Suppose `r > 0`, `0 < A < K`, and
the local map has a positive linearly stable orbit of exact period `n ≥ 1`. The uncoupled
representatives generate `n + 3` distinct stable cycles. In every open neighborhood `U` of
their union, sufficiently small positive dispersal has `n + 3` distinct linearly stable
periodic-orbit continuations, and Lebesgue-almost every nonnegative initial state approaches
one of these cycles. If `n` is not a power of two, there are infinitely many distinct
linearly unstable periodic orbits in the nonnegative quadrant.

Openness is relative to the nonnegative quadrant. Continuations are continuous branches of
periodic points with the same minimal periods, starting at the uncoupled representatives.
Convergence means that distance to the finite periodic orbit tends to zero; it does not
require a trajectory of period greater than one to tend to a single point. Linear stability
and instability refer to the complex eigenvalues of the minimal-period return derivative.

Source: I. Vortkamp, S. J. Schreiber, A. Hastings, and F. M. Hilker,
"Multiple Attractors and Long Transients in Spatially Structured Populations with an Allee
Effect", Bulletin of Mathematical Biology (2020),
https://doi.org/10.1007/s11538-020-00750-x. -/
theorem_wanted weak_coupling_attractors
    (r A K p : ℝ) (n : ℕ) (hr : 0 < r) (hA : 0 < A) (hAK : A < K)
    (hp : 0 < p) (hn : 1 ≤ n)
    (hperiod : Function.minimalPeriod (alleeMap r A K) p = n)
    (hstable : |deriv ((alleeMap r A K)^[n]) p| < 1)
    (U : Set (ℝ × ℝ))
    (hUopen : IsOpen (Subtype.val ⁻¹' U : Set {z : ℝ × ℝ // z ∈ quadrant}))
    (hU : ∀ j : Fin (n + 3), ∀ z ∈ Function.periodicOrbit (coupledMap r A K 0)
      (uncoupledRepresentative r A K p n j), z ∈ U) :
    let F := coupledMap r A K
    let a := uncoupledRepresentative r A K p n
    (∀ j, Function.minimalPeriod (F 0) (a j) = (if j.val = 0 then 1 else n) ∧
      IsLinearlyStableCycle (F 0) (a j)) ∧
    Function.Injective (fun j => Function.periodicOrbit (F 0) (a j)) ∧
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∃ q : ℝ → Fin (n + 3) → ℝ × ℝ,
        (∀ j, q 0 j = a j ∧ ContinuousOn (fun d => q d j) (Ico 0 ε)) ∧
        ∀ d : ℝ, 0 < d → d < ε →
          (∀ j, Function.minimalPeriod (F d) (q d j) = (if j.val = 0 then 1 else n) ∧
            IsLinearlyStableCycle (F d) (q d j) ∧
            ∀ z ∈ Function.periodicOrbit (F d) (q d j), z ∈ quadrant ∧ z ∈ U) ∧
          Function.Injective (fun j => Function.periodicOrbit (F d) (q d j)) ∧
          (∀ᵐ z ∂(volume.restrict quadrant), ∃ j : Fin (n + 3),
            Tendsto (fun t : ℕ => Metric.infDist ((F d)^[t] z)
              {w | w ∈ Function.periodicOrbit (F d) (q d j)}) atTop (𝓝 0)) ∧
          ((∀ k : ℕ, n ≠ 2 ^ k) →
            Set.Infinite {C : Cycle (ℝ × ℝ) | ∃ z ∈ quadrant,
              IsLinearlyUnstableCycle (F d) z ∧ C = Function.periodicOrbit (F d) z})

end WantedExt.Biology.AlleeTwoPatchAttractorsWanted
