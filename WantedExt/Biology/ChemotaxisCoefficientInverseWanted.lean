/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Identification of attraction–repulsion chemotaxis coefficients

On a bounded Lipschitz domain `Ω ⊆ ℝⁿ`, a cell density `u` moves up the gradient of an
attractant `v` and down the gradient of a repellent `w`. The two signal equations can be
elliptic (`τ = 0`) or parabolic (`τ = 1`). Boundary traces through a fixed final time,
together with the three final states and variation of all nonnegative initial data, determine
the chemotactic sensitivities and every Taylor coefficient of the three analytic reactions.

## Encoding

* `HasLipschitzBoundary` is the usual local Lipschitz-graph condition, expressed without
  choosing coordinate charts: near each boundary point the domain is a strict epigraph over
  the orthogonal complement of some unit vector.
* `IsSpatialC2Alpha` records spatial `C²` regularity and an `α`-Hölder second derivative.
  `IsScalarReaction` and `IsSignalReaction` state the source's holomorphy, spatial regularity,
  steady-state vanishing, first-order restrictions and multiplicative-separability conditions.
  The signal Taylor coefficients are named explicitly and their two-variable power series is
  required to sum to the reaction.
* `IsSolution` uses the classical regularity assumed by the source and the spatially weak form
  of the equations. Integration by parts encodes the three homogeneous Neumann conditions.
* `Observation` masks a trajectory away from `∂Ω × [0,T]` and `Ω̄ × {T}`. Thus equality of
  `measurementMap`s exposes exactly the boundary traces and final states, not the interior.
* `HasIndependentVariations` ties the source's high-order variations to derivatives at zero of
  smooth coordinate-independent one-parameter variations of the initial data and of their
  selected solutions.

Source: Y. Li, H. Liu and C. W. K. Lo, "Determining a parabolic-elliptic-elliptic
system by boundary observation of its non-negative solutions with biological applications",
arXiv:2509.04850v1 (2025), Definitions 1.1–1.4, Theorem 1.5 and Corollary 1.6,
https://doi.org/10.48550/arXiv.2509.04850.
-/

@[expose] public section

namespace WantedExt.Biology.ChemotaxisCoefficientInverseWanted

open Filter MeasureTheory Set
open scoped ContDiff Gradient NNReal Topology
open Laplacian

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Field (n : ℕ) := Space n → ℝ → ℝ

/-- A bounded domain has Lipschitz boundary when, near each boundary point, it is the strict
epigraph of a Lipschitz function over a hyperplane. The vector `e` supplies the local vertical
direction, and invariance of `φ` along `e` makes it a function of the orthogonal projection.
This is the source's standing "bounded Lipschitz domain" hypothesis. -/
def HasLipschitzBoundary {n : ℕ} (Ω : Set (Space n)) : Prop :=
  IsOpen Ω ∧ ∀ x ∈ frontier Ω, ∃ r : ℝ, 0 < r ∧ ∃ e : Space n, ‖e‖ = 1 ∧
    ∃ K : ℝ≥0, ∃ φ : Space n → ℝ, LipschitzWith K φ ∧ φ 0 = 0 ∧
      (∀ (z : Space n) (s : ℝ), φ (z + s • e) = φ z) ∧
      ∀ y ∈ Metric.ball x r,
        (y ∈ Ω ↔ inner ℝ (y - x) e < φ ((y - x) - (inner ℝ (y - x) e) • e))

/-- A bound for the spatial `C^{2+α}` norm on the closure of `Ω`: the value, first two
Fréchet derivatives and `α`-Hölder seminorm of the second derivative share one bound. -/
def HasSpatialC2AlphaBound {n : ℕ} (Ω : Set (Space n)) (α C : ℝ≥0)
    (f : Space n → ℝ) : Prop :=
  ContDiffOn ℝ 2 f (closure Ω) ∧
    (∀ x ∈ closure Ω, ‖f x‖ ≤ C) ∧
    (∀ x ∈ closure Ω, ‖fderiv ℝ f x‖ ≤ C) ∧
    (∀ x ∈ closure Ω, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C) ∧
    HolderOnWith C α (fun x => fderiv ℝ (fderiv ℝ f) x) (closure Ω)

/-- Spatial `C^{2+α}` regularity on the closure of `Ω`. -/
def IsSpatialC2Alpha {n : ℕ} (Ω : Set (Space n)) (α : ℝ≥0) (f : Space n → ℝ) : Prop :=
  ∃ C : ℝ≥0, HasSpatialC2AlphaBound Ω α C f

/-- Replace one coordinate of a Euclidean vector. -/
def updateCoord {n : ℕ} (x : Space n) (i : Fin n) (z : ℝ) : Space n :=
  WithLp.toLp 2 (Function.update x.ofLp i z)

/-- Independence of the coordinate `i` on `Ω`: changing only coordinate `i`, while remaining in
`Ω`, does not change the function. -/
def IsIndependentOfCoord {n : ℕ} (Ω : Set (Space n)) (i : Fin n)
    (f : Space n → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ z : ℝ, updateCoord x i z ∈ Ω → f (updateCoord x i z) = f x

/-- Multiplicative separability along coordinate `i`:
`A(x) = A₁(x with coordinate i removed) A₂(xᵢ)`, with the one-dimensional factor having nonzero
integral on every nonempty fiber of `Ω`. This is Definition 1.2 of Li–Liu–Lo. -/
def IsMultiplicativelySeparable {n : ℕ} (Ω : Set (Space n)) (i : Fin n)
    (A : Space n → ℝ) : Prop :=
  ∃ A₁ : Space n → ℝ, ∃ A₂ : ℝ → ℝ,
    (∀ x ∈ Ω, A x = A₁ x * A₂ (x i)) ∧
    (∀ x : Space n, ∀ z : ℝ, A₁ (updateCoord x i z) = A₁ x) ∧
    ∀ x ∈ Ω, (∫ z in {z : ℝ | updateCoord x i z ∈ Ω}, A₂ z) ≠ 0

/-- Geometry, time regime and known nonnegative constant state for the inverse problem. -/
structure Setup (n : ℕ) where
  /-- Spatial domain. -/
  Ω : Set (Space n)
  /-- Final observation time. -/
  T : ℝ
  /-- Hölder exponent. -/
  holderExp : ℝ≥0
  /-- Signal time-scale switch: `0` is elliptic and `1` is parabolic. -/
  τ : ℝ
  /-- Known constant cell-density state. -/
  u0 : ℝ
  /-- Known constant attractant state. -/
  v0 : ℝ
  /-- Known constant repellent state. -/
  w0 : ℝ

namespace Setup

/-- The source's standing geometric, temporal and equilibrium hypotheses. -/
structure StandingAssumptions {n : ℕ} (M : Setup n) : Prop where
  /-- Spatial dimension at least two. -/
  dimension : 2 ≤ n
  /-- The domain is nonempty. -/
  domain_nonempty : M.Ω.Nonempty
  /-- The domain is bounded. -/
  domain_bounded : Bornology.IsBounded M.Ω
  /-- The domain has Lipschitz boundary. -/
  lipschitz_boundary : HasLipschitzBoundary M.Ω
  /-- Positive final time. -/
  time_pos : 0 < M.T
  /-- `0 < α < 1`. -/
  holder_pos : 0 < M.holderExp
  /-- `0 < α < 1`. -/
  holder_lt_one : M.holderExp < 1
  /-- Elliptic or parabolic signal equations. -/
  tau_zero_or_one : M.τ = 0 ∨ M.τ = 1
  /-- Nonnegative constant state. -/
  equilibrium_nonneg : 0 ≤ M.u0 ∧ 0 ≤ M.v0 ∧ 0 ≤ M.w0

end Setup

/-- Coefficients of the general attraction–repulsion system. The reactions are extended to
complex state variables so that their source assumptions can be stated as holomorphy. -/
structure Parameters (n : ℕ) where
  /-- Attraction sensitivity. -/
  χ : ℝ
  /-- Repulsion sensitivity. -/
  ξ : ℝ
  /-- Cell reaction. -/
  F : Space n → ℂ → ℂ
  /-- Attractant reaction. -/
  G : Space n → ℂ → ℂ → ℂ
  /-- Repellent reaction. -/
  H : Space n → ℂ → ℂ → ℂ

/-- A scalar reaction belongs to the source's class `𝒜`: it is entire in the state variable,
locally bounded in the spatial `C^{2+α}` norm, real on real states, and vanishes at the known
steady state. Pointwise holomorphy together with the local uniform bounds encodes holomorphy
with values in the spatial Hölder space. -/
def IsScalarReaction {n : ℕ} (M : Setup n) (s0 : ℝ) (F : Space n → ℂ → ℂ) : Prop :=
  (∀ x, Differentiable ℂ (F x)) ∧
  (∀ R : ℝ≥0, ∃ C : ℝ≥0, ∀ z : ℂ, ‖z‖ ≤ R →
    HasSpatialC2AlphaBound M.Ω M.holderExp C (fun x => (F x z).re) ∧
    HasSpatialC2AlphaBound M.Ω M.holderExp C (fun x => (F x z).im)) ∧
  (∀ x ∈ M.Ω, ∀ s : ℝ, (F x s).im = 0) ∧
  ∀ x ∈ M.Ω, F x s0 = 0

/-- A term in the two-variable Taylor expansion used by Definitions 1.3 and 1.4. -/
noncomputable def signalSeriesTerm {n : ℕ} (c : ℕ → ℕ → Space n → ℝ)
    (s0 z0 : ℝ) (x : Space n) (z w : ℂ) (pq : ℕ × ℕ) : ℂ :=
  (c pq.1 pq.2 x : ℂ) * (z - s0) ^ pq.1 * (w - z0) ^ pq.2 /
    ((pq.1 + pq.2).factorial : ℂ)

/-- A two-state signal reaction belongs to the source's class `ℬ` or `𝒞`. Besides joint
holomorphy with locally uniform spatial `C^{2+α}` bounds and real values on real states, the
first signal coefficient is constant, the first cell-density coefficient is independent of
coordinate `i`, and every coefficient of total order at least two is multiplicatively separable
along `i`. The named coefficient family is required to sum to the reaction's Taylor series. -/
def IsSignalReaction {n : ℕ} (M : Setup n) (i : Fin n) (s0 z0 : ℝ)
    (G : Space n → ℂ → ℂ → ℂ) : Prop :=
  (∀ x, Differentiable ℂ (Function.uncurry (G x))) ∧
  (∀ R : ℝ≥0, ∃ C : ℝ≥0, ∀ z w : ℂ, ‖z‖ ≤ R → ‖w‖ ≤ R →
    HasSpatialC2AlphaBound M.Ω M.holderExp C (fun x => (G x z w).re) ∧
    HasSpatialC2AlphaBound M.Ω M.holderExp C (fun x => (G x z w).im)) ∧
  (∀ x ∈ M.Ω, ∀ s z : ℝ, (G x s z).im = 0) ∧
  (∀ x ∈ M.Ω, G x s0 z0 = 0) ∧
  ∃ c : ℕ → ℕ → Space n → ℝ,
    (∀ x z w, HasSum (signalSeriesTerm c s0 z0 x z w) (G x z w)) ∧
    (∀ p q, IsSpatialC2Alpha M.Ω M.holderExp (c p q)) ∧
    (∀ x ∈ M.Ω, c 0 0 x = 0) ∧
    (∃ a : ℝ, ∀ x ∈ M.Ω, c 0 1 x = a) ∧
    IsIndependentOfCoord M.Ω i (c 1 0) ∧
    ∀ p q, 2 ≤ p + q → IsMultiplicativelySeparable M.Ω i (c p q)

namespace Parameters

/-- Admissible attraction–repulsion coefficients at the setup's known constant state. -/
def IsAdmissible {n : ℕ} (P : Parameters n) (M : Setup n) (i : Fin n) : Prop :=
  0 < P.χ ∧ 0 < P.ξ ∧ IsScalarReaction M M.u0 P.F ∧
    IsSignalReaction M i M.u0 M.v0 P.G ∧ IsSignalReaction M i M.u0 M.w0 P.H

end Parameters

/-- Initial cell, attractant and repellent profiles. -/
structure InitialData (n : ℕ) where
  /-- Initial cell density. -/
  f : Space n → ℝ
  /-- Initial attractant concentration. -/
  g : Space n → ℝ
  /-- Initial repellent concentration. -/
  h : Space n → ℝ

/-- A space-time trajectory of the three fields. -/
structure Trajectory (n : ℕ) where
  /-- Cell density. -/
  u : Field n
  /-- Attractant concentration. -/
  v : Field n
  /-- Repellent concentration. -/
  w : Field n

namespace Setup

/-- Nonnegative `C^{2+α}` initial data, the domain of the positive measurement map. -/
def IsInitialData {n : ℕ} (M : Setup n) (d : InitialData n) : Prop :=
  IsSpatialC2Alpha M.Ω M.holderExp d.f ∧ IsSpatialC2Alpha M.Ω M.holderExp d.g ∧
    IsSpatialC2Alpha M.Ω M.holderExp d.h ∧
    (∀ x ∈ closure M.Ω, 0 ≤ d.f x) ∧ (∀ x ∈ closure M.Ω, 0 ≤ d.g x) ∧
    ∀ x ∈ closure M.Ω, 0 ≤ d.h x

/-- The source's `C^{1+α/2,2+α}` regularity. We record joint `C¹` regularity in the open
cylinder, continuity on its closure, spatial `C^{2+α}` slices and `α/2`-Hölder first time
derivatives. -/
def IsRegular {n : ℕ} (M : Setup n) (y : Field n) : Prop :=
  ContinuousOn (Function.uncurry y) (closure M.Ω ×ˢ Icc 0 M.T) ∧
  ContDiffOn ℝ 1 (Function.uncurry y) (M.Ω ×ˢ Ioo 0 M.T) ∧
  (∀ t ∈ Icc 0 M.T, IsSpatialC2Alpha M.Ω M.holderExp (fun x => y x t)) ∧
  ∃ C : ℝ≥0,
    (∀ t ∈ Icc 0 M.T,
      HolderOnWith C M.holderExp
        (fun x => fderiv ℝ (fderiv ℝ (fun z => y z t)) x) (closure M.Ω)) ∧
    ∀ x ∈ closure M.Ω,
      HolderOnWith C (M.holderExp / 2) (fun t => deriv (y x) t) (Icc 0 M.T)

/-- Classical positive solutions of the attraction–repulsion system, written in spatially weak
form. For every spatial `C¹` test function `φ`, integration by parts gives

`∫ uₜ φ = ∫ (-∇u·∇φ + χu∇v·∇φ - ξu∇w·∇φ + Fφ)`,

and analogously for `v,w`; these identities encode the homogeneous Neumann conditions. -/
def IsSolution {n : ℕ} (M : Setup n) (P : Parameters n) (d : InitialData n)
    (X : Trajectory n) : Prop :=
  M.IsRegular X.u ∧ M.IsRegular X.v ∧ M.IsRegular X.w ∧
  (∀ x ∈ closure M.Ω, ∀ t ∈ Icc 0 M.T, 0 ≤ X.u x t ∧ 0 ≤ X.v x t ∧ 0 ≤ X.w x t) ∧
  (∀ x ∈ closure M.Ω, X.u x 0 = d.f x ∧ X.v x 0 = d.g x ∧ X.w x 0 = d.h x) ∧
  ∀ t ∈ Ioo 0 M.T, ∀ φ : Space n → ℝ, ContDiffOn ℝ 1 φ (closure M.Ω) →
    (∫ x in M.Ω, deriv (X.u x) t * φ x) =
      ∫ x in M.Ω,
        (-inner ℝ (∇ (fun y => X.u y t) x) (∇ φ x) +
          P.χ * X.u x t * inner ℝ (∇ (fun y => X.v y t) x) (∇ φ x) -
          P.ξ * X.u x t * inner ℝ (∇ (fun y => X.w y t) x) (∇ φ x) +
          (P.F x (X.u x t)).re * φ x) ∧
    M.τ * (∫ x in M.Ω, deriv (X.v x) t * φ x) =
      ∫ x in M.Ω,
        (-inner ℝ (∇ (fun y => X.v y t) x) (∇ φ x) +
          (P.G x (X.u x t) (X.v x t)).re * φ x) ∧
    M.τ * (∫ x in M.Ω, deriv (X.w x) t * φ x) =
      ∫ x in M.Ω,
        (-inner ℝ (∇ (fun y => X.w y t) x) (∇ φ x) +
          (P.H x (X.u x t) (X.w x t)).re * φ x)

end Setup

/-- Boundary traces and final-time states. Values away from the observed sets are masked to zero
by `observe`, so this structure does not reveal the interior trajectory. -/
structure Observation (n : ℕ) where
  /-- Boundary trace of `u`. -/
  boundaryU : Field n
  /-- Boundary trace of `v`. -/
  boundaryV : Field n
  /-- Boundary trace of `w`. -/
  boundaryW : Field n
  /-- Final state of `u`. -/
  finalU : Space n → ℝ
  /-- Final state of `v`. -/
  finalV : Space n → ℝ
  /-- Final state of `w`. -/
  finalW : Space n → ℝ

/-- Restrict a trajectory to `∂Ω × [0,T]` and `Ω̄ × {T}`, masking all other values. -/
noncomputable def observe {n : ℕ} (M : Setup n) (X : Trajectory n) : Observation n := by
  classical
  exact
    { boundaryU := fun x t => if x ∈ frontier M.Ω ∧ t ∈ Icc 0 M.T then X.u x t else 0
      boundaryV := fun x t => if x ∈ frontier M.Ω ∧ t ∈ Icc 0 M.T then X.v x t else 0
      boundaryW := fun x t => if x ∈ frontier M.Ω ∧ t ∈ Icc 0 M.T then X.w x t else 0
      finalU := fun x => if x ∈ closure M.Ω then X.u x M.T else 0
      finalV := fun x => if x ∈ closure M.Ω then X.v x M.T else 0
      finalW := fun x => if x ∈ closure M.Ω then X.w x M.T else 0 }

/-- A selected solution for every admissible initial profile. This is the source's solution map;
its `measurementMap` is independent of the selection when the forward problem is unique. -/
structure SolutionOperator {n : ℕ} (M : Setup n) (P : Parameters n) where
  /-- Selected trajectory. -/
  solution : InitialData n → Trajectory n
  /-- Every admissible input is sent to a solution of the PDE system. -/
  isSolution : ∀ d, M.IsInitialData d → M.IsSolution P d (solution d)

/-- The positive measurement map: initial data are sent to boundary traces and final states. -/
noncomputable def measurementMap {n : ℕ} {M : Setup n} {P : Parameters n}
    (S : SolutionOperator M P) (d : InitialData n) : Observation n :=
  observe M (S.solution d)

/-- The `k`-fold real derivative, used for high-order variation. -/
noncomputable def iteratedDeriv : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | k + 1, f => deriv (iteratedDeriv k f)

/-- Existence of the derivatives through order `k` at zero. -/
def HasIteratedDerivativesAtZero (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ j, j < k → DifferentiableAt ℝ (iteratedDeriv j f) 0

/-- Smooth one-parameter initial data around the known constant state. -/
def IsSmoothInitialFamily {n : ℕ} (d : ℝ → InitialData n) : Prop :=
  (∀ x, ContDiff ℝ ∞ (fun ε => (d ε).f x)) ∧
    (∀ x, ContDiff ℝ ∞ (fun ε => (d ε).g x)) ∧
    ∀ x, ContDiff ℝ ∞ (fun ε => (d ε).h x)

/-- Every positive-order variation of an initial-data family is independent of coordinate `i`.
The source chooses such input variations in its high-order linearization. -/
def HasIndependentInitialVariations {n : ℕ} (Ω : Set (Space n)) (i : Fin n)
    (d : ℝ → InitialData n) : Prop :=
  ∀ k : ℕ,
    IsIndependentOfCoord Ω i
      (fun x => iteratedDeriv (k + 1) (fun ε => (d ε).f x) 0) ∧
    IsIndependentOfCoord Ω i
      (fun x => iteratedDeriv (k + 1) (fun ε => (d ε).g x) 0) ∧
    IsIndependentOfCoord Ω i
      (fun x => iteratedDeriv (k + 1) (fun ε => (d ε).h x) 0)

/-- Every positive-order solution variation is independent of coordinate `i`, as required in
Theorem 1.5. A variation is a derivative at `ε = 0` of the selected solution along a smooth
family of admissible nonnegative initial data whose own variations are coordinate-independent. -/
def HasIndependentVariations {n : ℕ} (M : Setup n) (P : Parameters n) (i : Fin n)
    (S : SolutionOperator M P) : Prop :=
  ∀ d : ℝ → InitialData n, IsSmoothInitialFamily d →
    HasIndependentInitialVariations M.Ω i d →
    ∀ r : ℝ, 0 < r → (∀ ε, |ε| < r → M.IsInitialData (d ε)) →
    ∀ k : ℕ, ∀ t ∈ Icc 0 M.T,
      (∀ x ∈ M.Ω, HasIteratedDerivativesAtZero (k + 1)
        (fun ε => (S.solution (d ε)).u x t)) ∧
      (∀ x ∈ M.Ω, HasIteratedDerivativesAtZero (k + 1)
        (fun ε => (S.solution (d ε)).v x t)) ∧
      (∀ x ∈ M.Ω, HasIteratedDerivativesAtZero (k + 1)
        (fun ε => (S.solution (d ε)).w x t)) ∧
      IsIndependentOfCoord M.Ω i
        (fun x => iteratedDeriv (k + 1) (fun ε => (S.solution (d ε)).u x t) 0) ∧
      IsIndependentOfCoord M.Ω i
        (fun x => iteratedDeriv (k + 1) (fun ε => (S.solution (d ε)).v x t) 0) ∧
      IsIndependentOfCoord M.Ω i
        (fun x => iteratedDeriv (k + 1) (fun ε => (S.solution (d ε)).w x t) 0)

/-- Equality of the chemotactic sensitivities and all three reactions on the physical domain
and real state variables. -/
def CoefficientsAgreeOn {n : ℕ} (Ω : Set (Space n))
    (P₁ P₂ : Parameters n) : Prop :=
  P₁.χ = P₂.χ ∧ P₁.ξ = P₂.ξ ∧
    (∀ x ∈ Ω, ∀ u : ℝ, P₁.F x u = P₂.F x u) ∧
    (∀ x ∈ Ω, ∀ u v : ℝ, P₁.G x u v = P₂.G x u v) ∧
    ∀ x ∈ Ω, ∀ u w : ℝ, P₁.H x u w = P₂.H x u w

/-- **Unique determination of attraction–repulsion chemotaxis coefficients** (Li–Liu–Lo,
Theorem 1.5). Let `Ω ⊆ ℝⁿ`, `n ≥ 2`, be a bounded Lipschitz domain, let `τ = 0` or `1`, and
fix a known nonnegative constant steady state. Let two parameter sets have positive
chemotactic sensitivities and reactions in the source's admissible classes `𝒜`, `ℬ`, `𝒞`:
holomorphic `C^{2+α}`-valued reactions vanishing at the steady state, with the signal
coefficients satisfying the constant, coordinate-independence and multiplicative-separability
conditions of Definitions 1.2–1.4. Suppose their selected nonnegative solutions have
`C^{1+α/2,2+α}` regularity and every high-order variation is independent of the same spatial
coordinate. If their boundary traces and final-time states agree for every nonnegative
`C^{2+α}` initial triple, then `χ`, `ξ`, `F`, `G` and `H` agree on the physical domain.

Source: Y. Li, H. Liu and C. W. K. Lo, arXiv:2509.04850v1 (2025), Theorem 1.5. -/
public theorem_wanted coefficients_eq_of_measurementMap_eq {n : ℕ} (M : Setup n)
    (hM : M.StandingAssumptions) (i : Fin n) (P₁ P₂ : Parameters n)
    (hP₁ : P₁.IsAdmissible M i) (hP₂ : P₂.IsAdmissible M i)
    (S₁ : SolutionOperator M P₁) (S₂ : SolutionOperator M P₂)
    (hvar₁ : HasIndependentVariations M P₁ i S₁)
    (hvar₂ : HasIndependentVariations M P₂ i S₂)
    (hmeas : ∀ d, M.IsInitialData d → measurementMap S₁ d = measurementMap S₂ d) :
    CoefficientsAgreeOn M.Ω P₁ P₂

/-- Parameters of the logistic attraction–repulsion model in Corollary 1.6. -/
structure LogisticParameters where
  /-- Attraction sensitivity. -/
  χ : ℝ
  /-- Repulsion sensitivity. -/
  ξ : ℝ
  /-- Intrinsic cell growth. -/
  r : ℝ
  /-- Logistic crowding coefficient. -/
  μ : ℝ
  /-- Attractant production. -/
  α : ℝ
  /-- Attractant decay. -/
  β : ℝ
  /-- Repellent production. -/
  γ : ℝ
  /-- Repellent decay. -/
  δ : ℝ

namespace LogisticParameters

/-- Positivity of the eight biological parameters in Corollary 1.6. -/
def Positive (B : LogisticParameters) : Prop :=
  0 < B.χ ∧ 0 < B.ξ ∧ 0 < B.r ∧ 0 < B.μ ∧ 0 < B.α ∧ 0 < B.β ∧
    0 < B.γ ∧ 0 < B.δ

/-- Logistic cell growth and linear signal kinetics as a special case of `Parameters`. -/
def toParameters (n : ℕ) (B : LogisticParameters) : Parameters n where
  χ := B.χ
  ξ := B.ξ
  F := fun _ u => (B.r : ℂ) * u - (B.μ : ℂ) * u ^ 2
  G := fun _ u v => (B.α : ℂ) * u - (B.β : ℂ) * v
  H := fun _ u w => (B.γ : ℂ) * u - (B.δ : ℂ) * w

end LogisticParameters

/-- **Logistic attraction–repulsion corollary** (Li–Liu–Lo, Corollary 1.6). For positive
logistic-growth, signal-production/decay and chemotactic parameters satisfying Theorem 1.5's
solution and variation hypotheses, equality of all boundary and final-state measurements for
all nonnegative initial data forces equality of all eight parameters.

Source: Y. Li, H. Liu and C. W. K. Lo, arXiv:2509.04850v1 (2025), Corollary 1.6. -/
public theorem_wanted logisticParameters_eq_of_measurementMap_eq {n : ℕ} (M : Setup n)
    (hM : M.StandingAssumptions) (i : Fin n) (B₁ B₂ : LogisticParameters)
    (hB₁ : B₁.Positive) (hB₂ : B₂.Positive)
    (hP₁ : (B₁.toParameters n).IsAdmissible M i)
    (hP₂ : (B₂.toParameters n).IsAdmissible M i)
    (S₁ : SolutionOperator M (B₁.toParameters n))
    (S₂ : SolutionOperator M (B₂.toParameters n))
    (hvar₁ : HasIndependentVariations M (B₁.toParameters n) i S₁)
    (hvar₂ : HasIndependentVariations M (B₂.toParameters n) i S₂)
    (hmeas : ∀ d, M.IsInitialData d → measurementMap S₁ d = measurementMap S₂ d) :
    B₁ = B₂

end WantedExt.Biology.ChemotaxisCoefficientInverseWanted
