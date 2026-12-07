/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.ThreeClassQuasispecies
public import Domains.Biology.Dynamics.Quasispecies
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public noncomputable section

namespace WantedExt.Biology.ThreePopulationQuasispeciesWanted

open Filter Topology Polynomial
open MathlibExt.Biology.Dynamics.Quasispecies
open Domains.Biology.CancerGenomics.ThreeClassQuasispecies

/-- Stable anomalous, genetically unstable, and malignant mutant fractions, in that order. -/
abbrev State := Fin 3 → ℝ

/-- Nonnegative cell fractions of total mass one. -/
def simplex : Set State :=
  Set.range (fun x : Convexity.StdSimplex ℝ (Fin 3) ↦
    (Convexity.StdSimplex.weights x : State))

/-- The affine plane containing the population simplex, allowing signed coordinates. -/
def massPlane : Set State := {x | ∑ i, x i = 1}

/-- The weighted sum `∑ i, f i * x i`; on the simplex it is the population mean fitness. -/
def meanFitness (f x : State) : ℝ := ∑ i, f i * x i

def malignantPoint : State := ![0, 0, 1]

/-- Lyapunov stability relative to `S`, quantified over every finite forward solution. -/
def StableOn (S : Set State) (F : State → State) (p : State) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (T : ℝ) (x : ℝ → State), 0 < T →
    IsIntegralCurveOn x (fun _ ↦ F) (Set.Icc 0 T) →
    x 0 ∈ S → dist (x 0) p < δ → ∀ t ∈ Set.Icc 0 T, dist (x t) p < ε

/-- Local attraction includes forward existence and convergence for every solution;
it is relative to the specified set of initial states. -/
def AttractsOn (S : Set State) (F : State → State) (p : State) : Prop :=
  ∃ δ > 0,
    (∀ y ∈ S, dist y p < δ → ∃ x : ℝ → State, x 0 = y ∧
      IsIntegralCurveOn x (fun _ ↦ F) (Set.Ici 0)) ∧
    (∀ x : ℝ → State, IsIntegralCurveOn x (fun _ ↦ F) (Set.Ici 0) →
      x 0 ∈ S → dist (x 0) p < δ → Tendsto x atTop (𝓝 p))

def AsymptoticallyStableOn (S : Set State) (F : State → State) (p : State) : Prop :=
  StableOn S F p ∧ AttractsOn S F p

/-- Along the fidelity path `s ↦ (Q s, R s)`, with field `field f (Q s) (R s)`, the equilibrium
branches `p` and `v` exchange stability at `s = c`: on an interval around `c` both branches are
`C²`, lie in the affine mass plane and are equilibria; they meet at `c` with distinct slopes; at
`c` the tangent matrix has the eigenvalue `0` and one negative eigenvalue; near the crossing
point they are the only equilibria of the mass plane; and `p` is asymptotically stable and `v`
unstable on the mass plane below `c`, the reverse above `c`. The invading branch may have
signed coordinates on one side of the crossing. -/
def TranscriticalExchange (f : State) (Q R : ℝ → ℝ) (p v : ℝ → State) (c : ℝ) : Prop :=
  ∃ ε > 0, ∃ η > 0,
    ContDiffOn ℝ 2 p (Set.Ioo (c - ε) (c + ε)) ∧
    ContDiffOn ℝ 2 v (Set.Ioo (c - ε) (c + ε)) ∧
    p c = v c ∧ deriv p c ≠ deriv v c ∧
    (∃ a < 0, (tangentMatrix f (Q c) (R c) (p c)).charpoly = X * (X - C a)) ∧
    (∀ s ∈ Set.Ioo (c - ε) (c + ε),
      p s ∈ massPlane ∧ v s ∈ massPlane ∧
        field f (Q s) (R s) (p s) = 0 ∧ field f (Q s) (R s) (v s) = 0 ∧
      (∀ x ∈ massPlane, dist x (p c) < η → field f (Q s) (R s) x = 0 → x = p s ∨ x = v s) ∧
      (s < c → AsymptoticallyStableOn massPlane (field f (Q s) (R s)) (p s) ∧
        ¬ StableOn massPlane (field f (Q s) (R s)) (v s)) ∧
      (c < s → ¬ StableOn massPlane (field f (Q s) (R s)) (p s) ∧
        AsymptoticallyStableOn massPlane (field f (Q s) (R s)) (v s)))

/-- Equilibria and error thresholds of the three-population tumorigenesis model with
positive fitnesses and fidelities in `(0,1)`, stated over the three-class model (`field`,
`facePoint`, `interiorPoint`, `jacobian`, `tangentMatrix`). The malignant vertex, the positive
unstable–malignant face equilibrium and the positive full equilibrium exhaust the equilibria in
the simplex. The vertex and face spectra are stated as characteristic polynomials of the tangent
and ambient Jacobians; the face eigenvalues correct equation (9) of the source using its Jacobian
(7).

Attraction and instability refer to nonlinear forward solutions relative to the simplex.
The strict malignant-attraction criterion is sufficient, not necessary: the class-1 threshold
still permits attraction with quadratic edge decay and exponential decay of class 0.
Transcritical exchanges are asserted at simple pairwise crossings, away from simultaneous
retained-rate equalities, with the varying fidelity remaining inside `(0,1)`. The boundary
case `r = 1` reduces to the single-master equation on the invariant face `x₂ = 0`. These
refinements use separate
binders for the boundary fidelity and the generic crossing parameters.

Source: V. Castillo, J. T. Lázaro and J. Sardanyés, "Dynamics and bifurcations in a simple
quasispecies model of tumorigenesis", arXiv:1411.6531 (2014), §§2–3, Remark 3.1, Jacobian (7)
and bifurcation analysis, https://doi.org/10.48550/arXiv.1411.6531; Computational and Applied
Mathematics 36 (2017), 415–431, https://doi.org/10.1007/s40314-015-0234-3. The source does not
prove the boundary case `f₁ r = f₂` (its stability analysis reads the signs of equation (8)),
the four exchanges as `TranscriticalExchange` states them (it reports one transcritical
bifurcation in `µ₁`, found numerically), or the corrected face spectrum (its equation (9)
differs). -/
public theorem_wanted equilibria_errorThresholds
    (f : State) (q r : ℝ) (hf : ∀ i, 0 < f i)
    (hq : q ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1) :
  (∀ x : State, x ∈ simplex ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1) ∧
  (∀ x : State, x ∈ simplex ∧ field f q r x = 0 ↔ x = malignantPoint ∨
    (f 2 < f 1 * r ∧ x = facePoint f r) ∨
    (f 1 * r < f 0 * q ∧ f 2 < f 0 * q ∧ x = interiorPoint f q r)) ∧
  ((tangentMatrix f q r malignantPoint).charpoly =
      (X - C (f 0 * q - f 2)) * (X - C (f 1 * r - f 2)) ∧
    (jacobian f q r malignantPoint).charpoly =
      (X - C (f 0 * q - f 2)) * (X - C (f 1 * r - f 2)) * (X - C (-f 2))) ∧
  (f 2 < f 1 * r →
    (tangentMatrix f q r (facePoint f r)).charpoly =
      (X - C (f 0 * q - f 1 * r)) * (X - C (f 2 - f 1 * r)) ∧
    (jacobian f q r (facePoint f r)).charpoly =
      (X - C (f 0 * q - f 1 * r)) * (X - C (f 2 - f 1 * r)) * (X - C (-(f 1 * r)))) ∧
  (∀ y ∈ simplex, ∃ x : ℝ → State, x 0 = y ∧
    IsIntegralCurveOn x (fun _ ↦ field f q r) (Set.Ici 0)) ∧
  (∀ (T : ℝ) (x : ℝ → State), 0 < T →
    IsIntegralCurveOn x (fun _ ↦ field f q r) (Set.Icc 0 T) →
    x 0 ∈ simplex → ∀ t ∈ Set.Icc 0 T, x t ∈ simplex) ∧
  (malignantPoint ∈ simplex ∧ field f q r malignantPoint = 0) ∧
  (f 0 * q < f 2 ∧ f 1 * r < f 2 →
    AsymptoticallyStableOn simplex (field f q r) malignantPoint) ∧
  ((f 0 * q < f 2 ↔ 1 - f 2 / f 0 < 1 - q) ∧
    (f 1 * r < f 2 ↔ 1 - f 2 / f 1 < 1 - r)) ∧
  (f 2 < f 0 * q ∨ f 2 < f 1 * r →
    ¬ StableOn simplex (field f q r) malignantPoint) ∧
  (f 1 * r = f 2 → f 2 < f 1 → f 0 * q < f 2 →
    AsymptoticallyStableOn simplex (field f q r) malignantPoint ∧
    (∀ u : ℝ, field f q r ![0, u, 1 - u] 1 = -(f 1 - f 2) * u ^ 2) ∧
    (∃ δ > 0, ∃ K > 0, ∃ c > 0, ∀ x : ℝ → State,
      IsIntegralCurveOn x (fun _ ↦ field f q r) (Set.Ici 0) →
      x 0 ∈ simplex → dist (x 0) malignantPoint < δ →
      ∀ t ≥ 0, 0 ≤ x t 0 ∧ x t 0 ≤ K * x 0 0 * Real.exp (-c * t))) ∧
  ((facePoint f r ∈ simplex ∧ field f q r (facePoint f r) = 0 ∧
    0 < facePoint f r 1 ∧ 0 < facePoint f r 2) ↔
    f 2 < f 1 ∧ f 2 < f 1 * r) ∧
  (f 2 < f 1 * r → meanFitness f (facePoint f r) = f 1 * r) ∧
  ((∀ i, 0 < interiorPoint f q r i) →
    interiorPoint f q r ∈ simplex ∧ field f q r (interiorPoint f q r) = 0 ∧
    meanFitness f (interiorPoint f q r) = f 0 * q) ∧
  (f 1 = f 2 → ¬ ∃ x ∈ simplex,
    field f q r x = 0 ∧ x 0 = 0 ∧ 0 < x 1 ∧ 0 < x 2) ∧
  (f 0 * q < f 2 → f 2 < f 1 →
    TranscriticalExchange f (fun _ ↦ q) (fun B ↦ B / f 1)
      (fun _ ↦ malignantPoint) (fun B ↦ facePoint f (B / f 1)) (f 2)) ∧
  (f 1 * r < f 2 → f 2 < f 0 →
    TranscriticalExchange f (fun A ↦ A / f 0) (fun _ ↦ r)
      (fun _ ↦ malignantPoint) (fun A ↦ interiorPoint f (A / f 0) r) (f 2)) ∧
  (f 2 < f 1 * r → f 1 * r < f 0 →
    TranscriticalExchange f (fun A ↦ A / f 0) (fun _ ↦ r)
      (fun _ ↦ facePoint f r) (fun A ↦ interiorPoint f (A / f 0) r) (f 1 * r)) ∧
  (f 2 < f 0 * q → f 0 * q < f 1 →
    TranscriticalExchange f (fun _ ↦ q) (fun B ↦ B / f 1)
      (fun B ↦ interiorPoint f q (B / f 1))
      (fun B ↦ facePoint f (B / f 1)) (f 0 * q)) ∧
  (∀ (g : State) (Q : ℝ), (∀ i, 0 < g i) → Q ∈ Set.Ioo 0 1 →
    (∀ u : ℝ, field g Q 1 ![u, 1 - u, 0] =
      ![g 1 * masterField (g 0 / g 1) Q u,
        -(g 1 * masterField (g 0 / g 1) Q u), 0]) ∧
    (∀ (T : ℝ) (x : ℝ → State), 0 < T →
      IsIntegralCurveOn x (fun _ ↦ field g Q 1) (Set.Icc 0 T) →
      x 0 ∈ simplex → x 0 2 = 0 → ∀ t ∈ Set.Icc 0 T, x t 2 = 0))

end WantedExt.Biology.ThreePopulationQuasispeciesWanted
