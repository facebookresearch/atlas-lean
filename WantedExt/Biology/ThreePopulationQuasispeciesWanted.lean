/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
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

/-- Stable anomalous, genetically unstable, and malignant mutant fractions, in that order. -/
abbrev State := Fin 3 → ℝ

/-- Nonnegative cell fractions of total mass one. -/
def simplex : Set State :=
  Set.range (fun x : Convexity.StdSimplex ℝ (Fin 3) ↦
    (Convexity.StdSimplex.weights x : State))

/-- The affine plane containing the population simplex, allowing signed coordinates. -/
def massPlane : Set State := {x | ∑ i, x i = 1}

/-- Population mean fitness. -/
def meanFitness (f x : State) : ℝ := ∑ i, f i * x i

/-- Forward mutation from stable anomalous cells to unstable cells to malignant mutants. -/
def field (f : State) (q r : ℝ) (x : State) : State :=
  ![f 0 * q * x 0 - meanFitness f x * x 0,
    f 0 * (1 - q) * x 0 + f 1 * r * x 1 - meanFitness f x * x 1,
    f 1 * (1 - r) * x 1 + f 2 * x 2 - meanFitness f x * x 2]

def malignantPoint : State := ![0, 0, 1]

/-- Coexistence of unstable cells and malignant mutants. -/
def facePoint (f : State) (r : ℝ) : State :=
  ![0, (f 1 * r - f 2) / (f 1 - f 2), f 1 * (1 - r) / (f 1 - f 2)]

/-- Unnormalized full-coexistence coordinates; their sum is the denominator `φ`. -/
def weights (f : State) (q r : ℝ) : State :=
  ![(f 0 * q - f 1 * r) * (f 0 * q - f 2),
    f 0 * (1 - q) * (f 0 * q - f 2), f 1 * (1 - r) * f 0 * (1 - q)]

def interiorPoint (f : State) (q r : ℝ) (i : Fin 3) : ℝ :=
  weights f q r i / ∑ k, weights f q r k

/-- The actual ambient derivative in the standard coordinate basis. -/
def jacobian (F : State → State) (x : State) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap

/-- The derivative on the mass-zero tangent plane, in coordinates `(u,v,-u-v)`. -/
def tangentMatrix (F : State → State) (x : State) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ jacobian F x i.castSucc j.castSucc - jacobian F x i.castSucc 2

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

/-- Two smooth equilibrium branches cross with distinct slopes and a simple zero tangent
eigenvalue, exchanging nonlinear stability on the affine mass plane. The invading branch
may have signed coordinates on one side of the crossing. -/
def TranscriticalExchange (F : ℝ → State → State) (p v : ℝ → State) (c : ℝ) : Prop :=
  ∃ ε > 0, ∃ η > 0,
    ContDiffOn ℝ 2 p (Set.Ioo (c - ε) (c + ε)) ∧
    ContDiffOn ℝ 2 v (Set.Ioo (c - ε) (c + ε)) ∧
    p c = v c ∧ deriv p c ≠ deriv v c ∧
    (∃ a < 0, (tangentMatrix (F c) (p c)).charpoly = X * (X - C a)) ∧
    (∀ s ∈ Set.Ioo (c - ε) (c + ε),
      p s ∈ massPlane ∧ v s ∈ massPlane ∧ F s (p s) = 0 ∧ F s (v s) = 0 ∧
      (∀ x ∈ massPlane, dist x (p c) < η → F s x = 0 → x = p s ∨ x = v s) ∧
      (s < c → AsymptoticallyStableOn massPlane (F s) (p s) ∧
        ¬ StableOn massPlane (F s) (v s)) ∧
      (c < s → ¬ StableOn massPlane (F s) (p s) ∧
        AsymptoticallyStableOn massPlane (F s) (v s)))

/-- The face-coexistence threshold is the single-master error threshold in relative fitness. -/
theorem facePoint_pos_iff (f : State) (r : ℝ) (h₂ : 0 < f 2) (h₁ : f 2 < f 1) :
    0 < facePoint f r 1 ↔ f 2 < f 1 * r := by
  have hσ : 1 < f 1 / f 2 := (one_lt_div h₂).mpr h₁
  have heq : facePoint f r 1 = masterEquilibrium (f 1 / f 2) r := by
    simp only [facePoint, Matrix.cons_val_one, Matrix.cons_val_zero, masterEquilibrium]
    field_simp [h₂.ne', sub_ne_zero.mpr h₁.ne']
  rw [heq, masterEquilibrium_pos_iff hσ]
  rw [div_mul_eq_mul_div, lt_div_iff₀ h₂, one_mul]

/-- Equilibria and error thresholds of the three-population tumorigenesis model with
positive fitnesses and fidelities in `(0,1)`. The malignant vertex, positive unstable–malignant
face equilibrium, and positive full equilibrium exhaust the population simplex. Spectral
claims use characteristic polynomials, including multiplicities and the transverse factor.
The face eigenvalues correct equation (9) of the source using its Jacobian (7).

Attraction and instability refer to nonlinear forward solutions relative to the simplex.
The strict malignant-attraction criterion is sufficient, not necessary: the class-1 threshold
still permits attraction with quadratic edge decay and exponential decay of class 0.
Transcritical exchanges are asserted at simple pairwise crossings, away from simultaneous
retained-rate equalities, with the varying fidelity remaining inside `(0,1)`. The boundary
case `r = 1` reduces to the single-master equation on the invariant face `x₂ = 0`; this initial
support condition is necessary when mutant fitnesses differ. These refinements use separate
binders for the boundary fidelity and the generic crossing parameters.

Source: V. Castillo, J. T. Lázaro and J. Sardanyés, "Dynamics and bifurcations in a simple
quasispecies model of tumorigenesis", arXiv:1411.6531 (2014), §§2–3, Remark 3.1, Jacobian (7)
and bifurcation analysis, https://doi.org/10.48550/arXiv.1411.6531; Computational and Applied
Mathematics 36 (2017), 415–431, https://doi.org/10.1007/s40314-015-0234-3. -/
public theorem_wanted equilibria_errorThresholds
    (f : State) (q r : ℝ) (hf : ∀ i, 0 < f i)
    (hq : q ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1) :
  (∀ x : State, x ∈ simplex ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1) ∧
  (∀ x : State, ∑ i, field f q r x i = meanFitness f x * (1 - ∑ i, x i)) ∧
  (∀ y ∈ simplex, ∃ x : ℝ → State, x 0 = y ∧
    IsIntegralCurveOn x (fun _ ↦ field f q r) (Set.Ici 0)) ∧
  (∀ (T : ℝ) (x : ℝ → State), 0 < T →
    IsIntegralCurveOn x (fun _ ↦ field f q r) (Set.Icc 0 T) →
    x 0 ∈ simplex → ∀ t ∈ Set.Icc 0 T, x t ∈ simplex) ∧
  (∀ x : State, x ∈ simplex ∧ field f q r x = 0 ↔
    x = malignantPoint ∨
    (f 2 < f 1 ∧ f 2 < f 1 * r ∧ x = facePoint f r) ∨
    ((∀ i, 0 < interiorPoint f q r i) ∧ x = interiorPoint f q r)) ∧
  (malignantPoint ∈ simplex ∧ field f q r malignantPoint = 0) ∧
  ((jacobian (field f q r) malignantPoint).charpoly =
    (X - C (f 0 * q - f 2)) * (X - C (f 1 * r - f 2)) * (X - C (-f 2))) ∧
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
  (f 2 < f 1 * r →
    meanFitness f (facePoint f r) = f 1 * r ∧
    (tangentMatrix (field f q r) (facePoint f r)).charpoly =
      (X - C (f 0 * q - f 1 * r)) * (X - C (f 2 - f 1 * r)) ∧
    (jacobian (field f q r) (facePoint f r)).charpoly =
      (X - C (f 0 * q - f 1 * r)) * (X - C (f 2 - f 1 * r)) * (X - C (-f 1 * r))) ∧
  ((∀ i, 0 < interiorPoint f q r i) ↔ f 1 * r < f 0 * q ∧ f 2 < f 0 * q) ∧
  ((∀ i, 0 < interiorPoint f q r i) →
    interiorPoint f q r ∈ simplex ∧ field f q r (interiorPoint f q r) = 0 ∧
    meanFitness f (interiorPoint f q r) = f 0 * q) ∧
  (∀ x ∈ massPlane, ∀ v : State,
    ∑ i, (jacobian (field f q r) x).mulVec v i = -meanFitness f x * ∑ i, v i) ∧
  (f 1 = f 2 → ¬ ∃ x ∈ simplex,
    field f q r x = 0 ∧ x 0 = 0 ∧ 0 < x 1 ∧ 0 < x 2) ∧
  (f 0 * q < f 2 → f 2 < f 1 →
    TranscriticalExchange (fun B ↦ field f q (B / f 1))
      (fun _ ↦ malignantPoint) (fun B ↦ facePoint f (B / f 1)) (f 2)) ∧
  (f 1 * r < f 2 → f 2 < f 0 →
    TranscriticalExchange (fun A ↦ field f (A / f 0) r)
      (fun _ ↦ malignantPoint) (fun A ↦ interiorPoint f (A / f 0) r) (f 2)) ∧
  (f 2 < f 1 * r → f 1 * r < f 0 →
    TranscriticalExchange (fun A ↦ field f (A / f 0) r)
      (fun _ ↦ facePoint f r) (fun A ↦ interiorPoint f (A / f 0) r) (f 1 * r)) ∧
  (f 2 < f 0 * q → f 0 * q < f 1 →
    TranscriticalExchange (fun B ↦ field f q (B / f 1))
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
