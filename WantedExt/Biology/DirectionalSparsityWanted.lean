/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import MathlibExt.Analysis.Convex.Subdifferential
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Directional sparsity in time for double-obstacle tumor therapies -/

@[expose] public section

namespace WantedExt.Biology.DirectionalSparsityWanted

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

abbrev Space := E 3
abbrev Field := ℝ → Space → ℝ
abbrev Control := Fin 2 → Field

def spaceMeasure (Ω : Set Space) : Measure Space := volume.restrict Ω

def timeMeasure (T : ℝ) : Measure ℝ := volume.restrict (Set.Ioo 0 T)

def cylinderMeasure (Ω : Set Space) (T : ℝ) : Measure (ℝ × Space) :=
  (timeMeasure T).prod (spaceMeasure Ω)

abbrev H (Ω : Set Space) := Lp ℝ 2 (spaceMeasure Ω)
abbrev CylinderL2 (Ω : Set Space) (T : ℝ) := Lp ℝ 2 (cylinderMeasure Ω T)
abbrev ControlL2 (Ω : Set Space) (T : ℝ) := Fin 2 → CylinderL2 Ω T

/-- Representatives are mapped to their `L²` classes; the fallback occurs only on null slices
under the membership conditions used below. -/
noncomputable def l2Class {S : Type*} [MeasurableSpace S] (m : Measure S) (f : S → ℝ) :
    Lp ℝ 2 m := by
  classical
  exact if hf : MemLp f 2 m then hf.toLp f else 0

noncomputable def slice (Ω : Set Space) (f : Field) (t : ℝ) : H Ω :=
  l2Class (spaceMeasure Ω) (f t)

noncomputable def sliceNorm (Ω : Set Space) (f : Field) (t : ℝ) : ℝ := ‖slice Ω f t‖

def flat (f : Field) : ℝ × Space → ℝ := fun z => f z.1 z.2

noncomputable def spacetimeIntegral (Ω : Set Space) (T : ℝ) (f : Field) : ℝ :=
  ∫ z, flat f z ∂cylinderMeasure Ω T

def SquareIntegrable (Ω : Set Space) (T : ℝ) (f : Field) : Prop :=
  MemLp (flat f) 2 (cylinderMeasure Ω T)

def IntegrableField (Ω : Set Space) (T : ℝ) (f : Field) : Prop :=
  Integrable (flat f) (cylinderMeasure Ω T)

/-- A smooth boundary has a local smooth defining function with nonzero differential. -/
def SmoothDomain (Ω : Set Space) : Prop :=
  IsOpen Ω ∧ Ω.Nonempty ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x ∈ frontier Ω, ∃ U : Set Space, IsOpen U ∧ x ∈ U ∧
      ∃ ρ : Space → ℝ, ContDiffOn ℝ ∞ ρ U ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
        Ω ∩ U = {y | y ∈ U ∧ ρ y < 0}

def SpatialH1 (Ω : Set Space) (f : Space → ℝ) (D : Fin 3 → Space → ℝ) : Prop :=
  MemH1On Ω f ∧ ∀ i, MemLp (D i) 2 (spaceMeasure Ω) ∧ IsWeakPartialDerivOn Ω i f (D i)

def SpatialH2 (Ω : Set Space) (f : Space → ℝ) (D : Fin 3 → Space → ℝ)
    (D2 : Fin 3 → Fin 3 → Space → ℝ) : Prop :=
  SpatialH1 Ω f D ∧ ∀ i j, MemLp (D2 i j) 2 (spaceMeasure Ω) ∧
    IsWeakPartialDerivOn Ω j (D i) (D2 i j)

/-- The zero normal trace in `H²`, expressed by Green's identity against every `H¹` test. -/
def ZeroNeumann (Ω : Set Space) (D : Fin 3 → Space → ℝ)
    (D2 : Fin 3 → Fin 3 → Space → ℝ) : Prop :=
  ∀ v : Space → ℝ, ∀ Dv : Fin 3 → Space → ℝ, SpatialH1 Ω v Dv →
    (∫ x, ((∑ i, D2 i i x) * v x + ∑ i, D i x * Dv i x) ∂spaceMeasure Ω) = 0

def MemW0 (Ω : Set Space) (f : Space → ℝ) : Prop :=
  ∃ D D2, SpatialH2 Ω f D D2 ∧ ZeroNeumann Ω D D2

structure Trajectory where
  value : Field
  dt : Field
  grad : Fin 3 → Field
  hess : Fin 3 → Fin 3 → Field

noncomputable def laplacian (a : Trajectory) : Field := fun t x => ∑ i, a.hess i i t x

/-- The absolutely continuous `H` representative, including its initial and terminal traces.
The Bochner integral representation with an `L²(0,T;H)` derivative defines `H¹(0,T;H)`. -/
def TimeH1 (Ω : Set Space) (T : ℝ) (a : Trajectory) : Prop :=
  SquareIntegrable Ω T a.value ∧ SquareIntegrable Ω T a.dt ∧
    (∀ t ∈ Set.Icc 0 T, MemLp (a.value t) 2 (spaceMeasure Ω)) ∧
    (∀ᵐ t ∂timeMeasure T, MemLp (a.dt t) 2 (spaceMeasure Ω)) ∧
    MemLp (slice Ω a.dt) 2 (timeMeasure T) ∧
    ∀ t ∈ Set.Icc 0 T,
      slice Ω a.value t = slice Ω a.value 0 + ∫ s in Set.Ioo 0 t, slice Ω a.dt s

def SpaceTimeH1 (Ω : Set Space) (T : ℝ) (a : Trajectory) : Prop :=
  SquareIntegrable Ω T a.value ∧ (∀ i, SquareIntegrable Ω T (a.grad i)) ∧
    ∀ᵐ t ∂timeMeasure T, SpatialH1 Ω (a.value t) (fun i => a.grad i t)

def SpaceTimeW0 (Ω : Set Space) (T : ℝ) (a : Trajectory) : Prop :=
  SpaceTimeH1 Ω T a ∧ (∀ i j, SquareIntegrable Ω T (a.hess i j)) ∧
    ∀ᵐ t ∂timeMeasure T, SpatialH2 Ω (a.value t) (fun i => a.grad i t)
      (fun i j => a.hess i j t) ∧ ZeroNeumann Ω (fun i => a.grad i t) (fun i j => a.hess i j t)

noncomputable def vNorm (Ω : Set Space) (a : Trajectory) (t : ℝ) : ℝ :=
  sliceNorm Ω a.value t + ∑ i, sliceNorm Ω (a.grad i) t

def InX (Ω : Set Space) (T : ℝ) (a : Trajectory) : Prop :=
  TimeH1 Ω T a ∧ SpaceTimeW0 Ω T a ∧ MemLp (vNorm Ω a) ∞ (timeMeasure T) ∧
    MemLp (flat a.value) ∞ (cylinderMeasure Ω T)

def InQ (Ω : Set Space) (T : ℝ) (a : Trajectory) : Prop :=
  TimeH1 Ω T a ∧ SpaceTimeH1 Ω T a ∧ slice Ω a.value 0 = 0

/-- The `H¹(0,T;H) ∩ L²(0,T;V)` graph. Its product norm is equivalent to the usual norm.
A member of the dual of `Q` is represented by a continuous linear extension to this graph
ambient space; extensions agreeing on `InQ` represent the same dual element. -/
abbrev QGraph (Ω : Set Space) (T : ℝ) :=
  CylinderL2 Ω T × CylinderL2 Ω T × (Fin 3 → CylinderL2 Ω T)

abbrev QDual (Ω : Set Space) (T : ℝ) := QGraph Ω T →L[ℝ] ℝ

noncomputable def graph (Ω : Set Space) (T : ℝ) (v : Trajectory) : QGraph Ω T :=
  (l2Class (cylinderMeasure Ω T) (flat v.value),
    l2Class (cylinderMeasure Ω T) (flat v.dt),
    fun i => l2Class (cylinderMeasure Ω T) (flat (v.grad i)))

noncomputable def pairing (Ω : Set Space) (T : ℝ) (Λ : QDual Ω T) (v : Trajectory) : ℝ :=
  Λ (graph Ω T v)

/-- The canonical embedding of `L²(Q)` into the test-space dual extends its inner product. -/
noncomputable def l2Dual (Ω : Set Space) (T : ℝ) (f : CylinderL2 Ω T) : QDual Ω T :=
  (innerSL ℝ f).comp (ContinuousLinearMap.fst ℝ (CylinderL2 Ω T)
    (CylinderL2 Ω T × (Fin 3 → CylinderL2 Ω T)))

structure Data where
  Ω : Set Space
  T : ℝ
  α : ℝ
  β : ℝ
  χ : ℝ
  b0 : ℝ
  b1 : ℝ
  b2 : ℝ
  κ : ℝ
  F2 : ℝ → ℝ
  P : ℝ → ℝ
  h : ℝ → ℝ
  lower : Fin 2 → ℝ
  upper : Fin 2 → ℝ
  targetQ : Field
  targetTerminal : Space → ℝ
  μ0 : Space → ℝ
  φ0 : Space → ℝ
  σ0 : Space → ℝ

/-- For `C³` functions, bounded classical derivatives through order three express `W³,∞`. -/
def BoundedC3 (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 f ∧ (∀ x, 0 ≤ f x) ∧
    ∀ k : ℕ, k ≤ 3 → MemLp (iteratedDeriv k f) ∞ volume

def DataHypotheses (D : Data) : Prop :=
  SmoothDomain D.Ω ∧ 0 < D.T ∧ 0 < D.α ∧ 0 < D.β ∧ 0 < D.χ ∧
    0 < D.b0 ∧ 0 ≤ D.b1 ∧ 0 ≤ D.b2 ∧ 0 < D.κ ∧
    ContDiff ℝ 5 D.F2 ∧ (∃ L : ℝ≥0, LipschitzWith L (deriv D.F2)) ∧
    BoundedC3 D.P ∧ BoundedC3 D.h ∧
    (∀ i, D.lower i < 0 ∧ 0 < D.upper i) ∧
    SquareIntegrable D.Ω D.T D.targetQ ∧
    MemLp D.targetTerminal 2 (spaceMeasure D.Ω) ∧
    MemH1On D.Ω D.μ0 ∧ MemLp D.μ0 ∞ (spaceMeasure D.Ω) ∧
    MemH1On D.Ω D.σ0 ∧ MemLp D.σ0 ∞ (spaceMeasure D.Ω) ∧
    MemW0 D.Ω D.φ0 ∧ ContinuousOn D.φ0 (closure D.Ω) ∧
    ∃ a b : ℝ, -1 < a ∧ a ≤ b ∧ b < 1 ∧ ∀ x ∈ closure D.Ω, a ≤ D.φ0 x ∧ D.φ0 x ≤ b

def Admissible (D : Data) (u : Control) : Prop :=
  ∀ i, MemLp (flat (u i)) ∞ (cylinderMeasure D.Ω D.T) ∧
    SquareIntegrable D.Ω D.T (u i) ∧
    (∀ᵐ t ∂timeMeasure D.T, MemLp (u i t) 2 (spaceMeasure D.Ω)) ∧
    Integrable (sliceNorm D.Ω (u i)) (timeMeasure D.T) ∧
    ∀ᵐ z ∂cylinderMeasure D.Ω D.T, D.lower i ≤ u i z.1 z.2 ∧ u i z.1 z.2 ≤ D.upper i

noncomputable def temporalPenalty (Ω : Set Space) (T : ℝ) (u : Control) : ℝ :=
  ∑ i, ∫ t, sliceNorm Ω (u i) t ∂timeMeasure T

noncomputable def controlClass (Ω : Set Space) (T : ℝ) (u : Control) : ControlL2 Ω T :=
  fun i => l2Class (cylinderMeasure Ω T) (flat (u i))

noncomputable def classPenalty (Ω : Set Space) (T : ℝ) (u : ControlL2 Ω T) : ℝ :=
  temporalPenalty Ω T (fun i t x => u i (t, x))

/-- `lam ∈ ∂g(u)` on `L²(Q)²`, represented by its `L²` density. -/
def TemporalSubgradient (D : Data) (u lam : Control) : Prop :=
  (∀ i, SquareIntegrable D.Ω D.T (lam i)) ∧
    ∃ L : ControlL2 D.Ω D.T →L[ℝ] ℝ,
      L ∈ MetaMathlibExt.convexSubdifferential
        (fun w => (classPenalty D.Ω D.T w : EReal)) (controlClass D.Ω D.T u) ∧
      ∀ w : ControlL2 D.Ω D.T,
        L w = ∑ i, ∫ z, lam i z.1 z.2 * w i z ∂cylinderMeasure D.Ω D.T

structure State where
  μ : Trajectory
  φ : Trajectory
  σ : Trajectory
  ξ : Field

noncomputable def reaction (D : Data) (s : State) : Field := fun t x =>
  D.P (s.φ.value t x) * (s.σ.value t x + D.χ * (1 - s.φ.value t x) - s.μ.value t x)

/-- Common state equations with weak spatial derivatives, Neumann data and `H` traces. -/
def StateEquations (D : Data) (u : Control) (s : State) : Prop :=
  TimeH1 D.Ω D.T s.μ ∧ TimeH1 D.Ω D.T s.φ ∧ TimeH1 D.Ω D.T s.σ ∧
    SpaceTimeW0 D.Ω D.T s.μ ∧ SpaceTimeW0 D.Ω D.T s.φ ∧ SpaceTimeW0 D.Ω D.T s.σ ∧
    SquareIntegrable D.Ω D.T s.ξ ∧
    slice D.Ω s.μ.value 0 = l2Class (spaceMeasure D.Ω) D.μ0 ∧
    slice D.Ω s.φ.value 0 = l2Class (spaceMeasure D.Ω) D.φ0 ∧
    slice D.Ω s.σ.value 0 = l2Class (spaceMeasure D.Ω) D.σ0 ∧
    ∀ᵐ z ∂cylinderMeasure D.Ω D.T,
      D.α * s.μ.dt z.1 z.2 + s.φ.dt z.1 z.2 - laplacian s.μ z.1 z.2 =
        reaction D s z.1 z.2 - D.h (s.φ.value z.1 z.2) * u 0 z.1 z.2 ∧
      D.β * s.φ.dt z.1 z.2 - laplacian s.φ z.1 z.2 + s.ξ z.1 z.2 +
          deriv D.F2 (s.φ.value z.1 z.2) = s.μ.value z.1 z.2 + D.χ * s.σ.value z.1 z.2 ∧
      s.σ.dt z.1 z.2 - laplacian s.σ z.1 z.2 =
        -D.χ * laplacian s.φ z.1 z.2 - reaction D s z.1 z.2 + u 1 z.1 z.2

/-- The normal cone to `[-1,1]`, equivalently the subdifferential of its indicator. -/
def ObstacleSelection (φ ξ : ℝ) : Prop :=
  φ ∈ Set.Icc (-1) 1 ∧ ∀ w ∈ Set.Icc (-1 : ℝ) 1, ξ * (w - φ) ≤ 0

def SolvesState (D : Data) (u : Control) (s : State) : Prop :=
  StateEquations D u s ∧
    ∀ᵐ z ∂cylinderMeasure D.Ω D.T, ObstacleSelection (s.φ.value z.1 z.2) (s.ξ z.1 z.2)

noncomputable def objective (D : Data) (u : Control) (s : State) : ℝ :=
  D.b1 / 2 * spacetimeIntegral D.Ω D.T (fun t x => (s.φ.value t x - D.targetQ t x) ^ 2) +
    D.b2 / 2 * (∫ x, (s.φ.value D.T x - D.targetTerminal x) ^ 2 ∂spaceMeasure D.Ω) +
    D.b0 / 2 * (∑ i, spacetimeIntegral D.Ω D.T (fun t x => u i t x ^ 2)) +
    D.κ * temporalPenalty D.Ω D.T u

def Optimal (D : Data) (u : Control) (s : State) : Prop :=
  Admissible D u ∧ SolvesState D u s ∧
    ∀ v : Control, ∀ z : State, Admissible D v → SolvesState D v z →
      objective D u s ≤ objective D v z

structure Adjoint (Ω : Set Space) (T : ℝ) where
  p : Trajectory
  q : Trajectory
  r : Trajectory
  Λ : QDual Ω T
  lam : Control

noncomputable def gradientProduct (a b : Trajectory) : Field :=
  fun t x => ∑ i, a.grad i t x * b.grad i t x

/-- Each entry is a separate term in the weak identity, so integrability is checked termwise. -/
noncomputable def adjointTerms (D : Data) (u : Control) (s : State)
    (A : Adjoint D.Ω D.T) (v : Trajectory) : List Field :=
  [fun t x => -(A.p.value t x + D.β * A.q.value t x) * v.dt t x,
   fun t x => -gradientProduct A.q v t x,
   fun t x => D.χ * gradientProduct A.r v t x,
   fun t x => -deriv (deriv D.F2) (s.φ.value t x) * A.q.value t x * v.value t x,
   fun t x => -deriv D.h (s.φ.value t x) * u 0 t x * A.p.value t x * v.value t x,
   fun t x => deriv D.P (s.φ.value t x) *
     (s.σ.value t x + D.χ * (1 - s.φ.value t x) - s.μ.value t x) *
     (A.p.value t x - A.r.value t x) * v.value t x,
   fun t x => -D.χ * D.P (s.φ.value t x) * (A.p.value t x - A.r.value t x) * v.value t x,
   fun t x => D.b1 * (s.φ.value t x - D.targetQ t x) * v.value t x]

def AdjointEquations (D : Data) (u : Control) (s : State) (A : Adjoint D.Ω D.T) : Prop :=
  InX D.Ω D.T A.p ∧ InX D.Ω D.T A.r ∧ SpaceTimeH1 D.Ω D.T A.q ∧
    MemLp (sliceNorm D.Ω A.q.value) ∞ (timeMeasure D.T) ∧
    slice D.Ω A.p.value D.T = 0 ∧ slice D.Ω A.r.value D.T = 0 ∧
    (∀ v : Trajectory, InQ D.Ω D.T v →
      (∀ f ∈ adjointTerms D u s A v, IntegrableField D.Ω D.T f) ∧
      Integrable (fun x => (s.φ.value D.T x - D.targetTerminal x) * v.value D.T x)
        (spaceMeasure D.Ω) ∧
      pairing D.Ω D.T A.Λ v =
        ((adjointTerms D u s A v).map (spacetimeIntegral D.Ω D.T)).sum +
          D.b2 * ∫ x, (s.φ.value D.T x - D.targetTerminal x) * v.value D.T x ∂spaceMeasure D.Ω) ∧
    ∀ᵐ z ∂cylinderMeasure D.Ω D.T,
      -D.α * A.p.dt z.1 z.2 - laplacian A.p z.1 z.2 - A.q.value z.1 z.2 +
        D.P (s.φ.value z.1 z.2) * (A.p.value z.1 z.2 - A.r.value z.1 z.2) = 0 ∧
      -A.r.dt z.1 z.2 - laplacian A.r z.1 z.2 - D.χ * A.q.value z.1 z.2 -
        D.P (s.φ.value z.1 z.2) * (A.p.value z.1 z.2 - A.r.value z.1 z.2) = 0

noncomputable def controlDerivative (D : Data) (s : State) (A : Adjoint D.Ω D.T) : Control :=
  fun i t x => if i = 0 then -D.h (s.φ.value t x) * A.p.value t x else A.r.value t x

def VariationalInequality (D : Data) (u : Control) (s : State) (A : Adjoint D.Ω D.T) : Prop :=
  ∀ v : Control, Admissible D v →
    let integrand : Field := fun t x => ∑ i,
      (controlDerivative D s A i t x + D.b0 * u i t x + D.κ * A.lam i t x) * (v i t x - u i t x)
    IntegrableField D.Ω D.T integrand ∧ 0 ≤ spacetimeIntegral D.Ω D.T integrand

def FirstOrderConditions (D : Data) (u : Control) (s : State) (A : Adjoint D.Ω D.T) : Prop :=
  AdjointEquations D u s A ∧ TemporalSubgradient D u A.lam ∧ VariationalInequality D u s A

noncomputable def logObstacleDerivative (γ φ : ℝ) : ℝ := γ * Real.log ((1 + φ) / (1 - φ))

noncomputable def logObstacleSecondDerivative (γ φ : ℝ) : ℝ := 2 * γ / (1 - φ ^ 2)

def QuenchedState (D : Data) (γ : ℝ) (u : Control) (s : State) : Prop :=
  StateEquations D u s ∧ ∀ᵐ z ∂cylinderMeasure D.Ω D.T,
    -1 < s.φ.value z.1 z.2 ∧ s.φ.value z.1 z.2 < 1 ∧
      s.ξ z.1 z.2 = logObstacleDerivative γ (s.φ.value z.1 z.2)

noncomputable def adaptedObjective (D : Data) (reference u : Control) (s : State) : ℝ :=
  objective D u s + 1 / 2 * ∑ i,
    spacetimeIntegral D.Ω D.T (fun t x => (u i t x - reference i t x) ^ 2)

/-- Strong and weak `L²(Q)` convergence are invariant under changes of representatives. -/
def StrongL2Limit (Ω : Set Space) (T : ℝ) (f : ℕ → Field) (g : Field) : Prop :=
  Tendsto (fun n => eLpNorm (flat (fun t x => f n t x - g t x)) 2 (cylinderMeasure Ω T))
    atTop (𝓝 0)

def WeakL2Limit (Ω : Set Space) (T : ℝ) (f : ℕ → Field) (g : Field) : Prop :=
  ∀ w : CylinderL2 Ω T, Tendsto
    (fun n => ∫ z, flat (f n) z * w z ∂cylinderMeasure Ω T) atTop
    (𝓝 (∫ z, flat g z * w z ∂cylinderMeasure Ω T))

/-- Deep-quench provenance: adapted optimal logarithmic problems, their smooth first-order
conditions, and convergence of the singular densities in the test-space dual pairing. -/
def DeepQuenchLimit (D : Data) (u : Control) (s : State) (A : Adjoint D.Ω D.T) : Prop :=
  ∃ γ : ℕ → ℝ, ∃ un : ℕ → Control, ∃ sn : ℕ → State, ∃ An : ℕ → Adjoint D.Ω D.T,
    (∀ n, 0 < γ n ∧ γ n ≤ 1) ∧ Tendsto γ atTop (𝓝 0) ∧
    (∀ n, Admissible D (un n) ∧ QuenchedState D (γ n) (un n) (sn n) ∧
      (∀ v z, Admissible D v → QuenchedState D (γ n) v z →
        adaptedObjective D u (un n) (sn n) ≤ adaptedObjective D u v z) ∧
      AdjointEquations D (un n) (sn n) (An n) ∧ TemporalSubgradient D (un n) (An n).lam ∧
      (∀ v, Admissible D v →
        let integrand : Field := fun t x => ∑ i,
          (controlDerivative D (sn n) (An n) i t x + D.b0 * un n i t x +
            (un n i t x - u i t x) + D.κ * (An n).lam i t x) * (v i t x - un n i t x)
        IntegrableField D.Ω D.T integrand ∧ 0 ≤ spacetimeIntegral D.Ω D.T integrand) ∧
      (∀ v, InQ D.Ω D.T v →
        let density : Field := fun t x =>
          logObstacleSecondDerivative (γ n) ((sn n).φ.value t x) * (An n).q.value t x * v.value t x
        IntegrableField D.Ω D.T density ∧
          pairing D.Ω D.T (An n).Λ v = spacetimeIntegral D.Ω D.T density)) ∧
    (∀ i, StrongL2Limit D.Ω D.T (fun n => un n i) (u i)) ∧
    StrongL2Limit D.Ω D.T (fun n => (sn n).φ.value) s.φ.value ∧
    StrongL2Limit D.Ω D.T (fun n => (sn n).μ.value) s.μ.value ∧
    StrongL2Limit D.Ω D.T (fun n => (sn n).σ.value) s.σ.value ∧
    StrongL2Limit D.Ω D.T (fun n => (An n).p.value) A.p.value ∧
    StrongL2Limit D.Ω D.T (fun n => (An n).r.value) A.r.value ∧
    WeakL2Limit D.Ω D.T (fun n => (An n).q.value) A.q.value ∧
    (∀ i, WeakL2Limit D.Ω D.T (fun n => (An n).q.grad i) (A.q.grad i)) ∧
    (∀ i, WeakL2Limit D.Ω D.T (fun n => (An n).lam i) (A.lam i)) ∧
    ∀ v, InQ D.Ω D.T v →
      Tendsto (fun n => pairing D.Ω D.T (An n).Λ v) atTop (𝓝 (pairing D.Ω D.T A.Λ v))

def DirectionalSparsity (D : Data) (u : Control) (s : State) (A : Adjoint D.Ω D.T) : Prop :=
  ∀ᵐ t ∂timeMeasure D.T,
    (sliceNorm D.Ω (u 0) t = 0 ↔
      sliceNorm D.Ω (fun τ x => D.h (s.φ.value τ x) * A.p.value τ x) t ≤ D.κ) ∧
    (sliceNorm D.Ω (u 1) t = 0 ↔ sliceNorm D.Ω A.r.value t ≤ D.κ)

/-- Directional sparsity in time for optimal therapies in a double-obstacle phase-field tumor
model on a bounded smooth domain in three dimensions. Under the coefficient, target, initial
separation and control-box hypotheses, an optimal state-control pair has limit adjoints and
a temporal group-norm subgradient satisfying the weak adjoint system and the control
variational inequality. The multiplier is obtained as the dual-pairing limit of the
logarithmic deep-quench densities `γ F₁,log''(φγ) qγ`.

For every tuple satisfying those first-order conditions, almost every time slice of therapy
one vanishes exactly when `‖h(φ)p‖₂ ≤ κ`, and therapy two vanishes exactly when `‖r‖₂ ≤ κ`.
No uniqueness of the adjoints is assumed. The threshold includes equality, and zero means
zero on the whole spatial domain in `L²`, rather than pointwise spatial sparsity.

The smooth-domain and continuous initial representative clauses make explicit the source's
smooth boundary and strict separation on the closure. Integrability clauses and `L²` classes
make weak derivatives, traces, dual pairings and time slices independent of representatives.
The weak identity includes the Neumann condition for `q` and terminal condition for `p + βq`.

Sources: P. Colli, A. Signori and J. Sprekels, "Optimal Control Problems with Sparsity for Tumor
Growth Models Involving Variational Inequalities", Journal of Optimization Theory and
Applications 194 (2022), 25–58, https://doi.org/10.1007/s10957-022-02000-7; arXiv:2104.09814,
https://doi.org/10.48550/arXiv.2104.09814, Sections 2 and 4, Theorem 5.2, Remark 5.3,
Lemma 6.2 and Theorem 6.3. -/
public theorem_wanted directionalSparsityInTime (D : Data) (u : Control) (s : State)
    (hdata : DataHypotheses D) (hoptimal : Optimal D u s) :
    (∃ A : Adjoint D.Ω D.T, FirstOrderConditions D u s A ∧ DeepQuenchLimit D u s A) ∧
      ∀ A : Adjoint D.Ω D.T, FirstOrderConditions D u s A → DirectionalSparsity D u s A

end

end WantedExt.Biology.DirectionalSparsityWanted
