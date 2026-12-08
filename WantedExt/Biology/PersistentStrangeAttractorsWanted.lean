/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.Replicator
public import Mathlib

@[expose] public section

namespace WantedExt.Biology.PersistentStrangeAttractorsWanted

open Set Filter Topology MeasureTheory Polynomial

abbrev State := Fin 3 → ℝ
abbrev SectionState := Fin 2 → ℝ
abbrev VectorField := State → State

def cube : Set State := {x | ∀ i, x i ∈ Icc 0 1}

def growth (μ : ℝ) (x : State) : State :=
  ![12 - μ + (μ - 14) * x 0 - 20 * x 1 - 4 * x 2,
    -10 + 20 * x 0 + 4 * x 1 - 4 * x 2,
    27 - 54 * x 0 + 11 * x 1 - 4 * x 2]

def vectorField (μ : ℝ) (x : State) : State :=
  fun i => x i * (1 - x i) * growth μ x i

noncomputable def equilibrium (μ : ℝ) : State :=
  ![(7 * μ - 1042) / (7 * μ - 2014),
    37 * (μ - 10) / (7 * μ - 2014),
    109 * (μ - 10) / (2 * (7 * μ - 2014))]

def frequencies (x : State) : Fin 3 × Fin 2 → ℝ :=
  fun a => if a.2 = 0 then 1 - x a.1 else x a.1

def groupPayoff (μ : ℝ) (q : Fin 3 × Fin 2 → ℝ) (α : Fin 3) (i : Fin 2) : ℝ :=
  if i = 0 then 0 else growth μ (fun β => q (β, 1)) α

/-- Subtracting each group's mean permits reuse of the single-population solution relation:
on group-normalized states the total mean of these adjusted fitnesses is zero. -/
def normalizedFitness (μ : ℝ) (q : Fin 3 × Fin 2 → ℝ) (a : Fin 3 × Fin 2) : ℝ :=
  groupPayoff μ q a.1 a.2 -
    MathlibExt.Biology.Dynamics.Replicator.meanFitness
      (fun _ i => groupPayoff μ q a.1 i) (fun i => q (a.1, i))

def CubeInvariant (f : VectorField) : Prop :=
  ∀ (γ : ℝ → State) (s t : ℝ),
    (∀ u ∈ uIcc s t, HasDerivAt γ (f (γ u)) u) → γ s ∈ cube → γ t ∈ cube

def Admissible (f : VectorField) : Prop :=
  ContDiff ℝ 2 f ∧ CubeInvariant f

def C2Tolerance (ε : State → ℝ) : Prop :=
  Continuous ε ∧ ∀ x, 0 < ε x

/-- Whitney bounds control the field and derivatives through order two at every point
of Euclidean space, with a positive continuous point-dependent tolerance. -/
def C2Close (f h : VectorField) (ε : State → ℝ) : Prop :=
  ∀ n : ℕ, n ≤ 2 → ∀ x : State,
    ‖iteratedFDeriv ℝ n h x - iteratedFDeriv ℝ n f x‖ < ε x

def C2Neighbourhood (f : VectorField) (U : Set VectorField) : Prop :=
  f ∈ U ∧ (∀ h ∈ U, Admissible h) ∧
    ∃ ε : State → ℝ, C2Tolerance ε ∧
      ∀ h, Admissible h → C2Close f h ε → h ∈ U

def C2ContinuousOn (g : ℝ → VectorField) (J : Set ℝ) : Prop :=
  ∀ lam ∈ J, ∀ ε : State → ℝ, C2Tolerance ε → ∃ δ > 0,
    ∀ η ∈ J, |η - lam| < δ → C2Close (g lam) (g η) ε

/-- The flow is required only on the invariant cube. -/
def FlowSolves (f : VectorField) (φ : Flow ℝ cube) : Prop :=
  ∀ (x : cube) (t : ℝ),
    HasDerivAt (fun s => (φ s x : State)) (f (φ t x)) t

noncomputable def jacobian (n : ℕ) (F : (Fin n → ℝ) → Fin n → ℝ)
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => fderiv ℝ F x (Pi.single j 1) i

def SaddleFocus (f : VectorField) (q : State) : Prop :=
  f q = 0 ∧ ∃ u ω s : ℝ, 0 < u ∧ 0 < ω ∧ 0 < s ∧ 2 * u < s ∧
    (jacobian 3 f q).charpoly =
      (X + C s) * ((X - C u) ^ 2 + C (ω ^ 2))

/-- Positive largest Lyapunov exponent along a nonstationary model solution, using the
operator norm of the fundamental variational solution initialized at the identity. -/
def PositiveModelLyapunov (μ : ℝ) : Prop :=
  ∃ (γ : ℝ → State) (W : ℝ → State →L[ℝ] State) (L : ℝ),
    MathlibExt.Biology.Dynamics.Replicator.IsSolution (normalizedFitness μ)
      (fun t => frequencies (γ t)) ∧
    γ 0 ∈ interior cube ∧ vectorField μ (γ 0) ≠ 0 ∧
    (∀ t, 0 ≤ t → γ t ∈ cube) ∧ W 0 = ContinuousLinearMap.id ℝ State ∧
    (∀ v t, 0 ≤ t → HasDerivAt (fun s => W s v)
      (fderiv ℝ (vectorField μ) (γ t) (W t v)) t) ∧
    0 < L ∧ Tendsto (fun t : ℝ => Real.log ‖W t‖ / t) atTop (𝓝 L)

def Homoclinic (f : VectorField) (q : State) : Prop :=
  ∃ (φ : Flow ℝ cube) (x : cube), FlowSolves f φ ∧ (x : State) ≠ q ∧
    Tendsto (fun t => (φ t x : State)) atTop (𝓝 q) ∧
    Tendsto (fun t => (φ t x : State)) atBot (𝓝 q)

/-- Continuation follows a Whitney-continuous path of admissible fields and
nondegenerate saddle-focus equilibria from the model's interior equilibrium. -/
def ContinuedEquilibrium (μ : ℝ) (h : VectorField) (q : State) : Prop :=
  ∃ (k : ℝ → VectorField) (e : ℝ → State),
    C2ContinuousOn k (Icc 0 1) ∧ ContinuousOn e (Icc 0 1) ∧
    k 0 = vectorField μ ∧ k 1 = h ∧ e 0 = equilibrium μ ∧ e 1 = q ∧
    ∀ t ∈ Icc 0 1, Admissible (k t) ∧ e t ∈ interior cube ∧ SaddleFocus (k t) (e t)

/-- Numerical Facts 1–5 are assumptions. Homoclinic perturbations are arbitrarily close
in the all-space C² Whitney topology used for the theorem's neighborhoods. -/
def NumericalFacts (μ : ℝ) : Prop :=
  PositiveModelLyapunov μ ∧ SaddleFocus (vectorField μ) (equilibrium μ) ∧
    ∀ ε : State → ℝ, C2Tolerance ε →
      ∃ (h : VectorField) (q : State), Admissible h ∧
        C2Close (vectorField μ) h ε ∧ ContinuedEquilibrium μ h q ∧ Homoclinic h q

/-- A C² local return diffeomorphism on a transverse section; the positive return time
is the first subsequent intersection with that section along the actual flow. -/
def FirstReturnMap (f : VectorField) (D : Set SectionState)
    (P : SectionState → SectionState) : Prop :=
  ∃ (sectionDomain : Set SectionState) (σ : SectionState → State)
      (φ : Flow ℝ cube) (τ : SectionState → ℝ),
    IsOpen sectionDomain ∧ IsOpen D ∧ D.Nonempty ∧ D ⊆ sectionDomain ∧
    ContDiffOn ℝ 2 σ sectionDomain ∧ Topology.IsEmbedding (fun x : sectionDomain => σ x) ∧
    (∀ x ∈ sectionDomain, σ x ∈ interior cube) ∧ FlowSolves f φ ∧
    ContDiffOn ℝ 2 P D ∧ ContDiffOn ℝ 2 τ D ∧ InjOn P D ∧
    (∀ x ∈ D, ∃ e : SectionState ≃L[ℝ] SectionState,
      fderiv ℝ P x = e.toContinuousLinearMap) ∧
    ∀ x ∈ D, 0 < τ x ∧ P x ∈ sectionDomain ∧
      LinearIndependent ℝ
        ![fderiv ℝ σ x (Pi.single 0 1),
          fderiv ℝ σ x (Pi.single 1 1), f (σ x)] ∧
      ∃ hx : σ x ∈ cube,
        (φ (τ x) ⟨σ x, hx⟩ : State) = σ (P x) ∧
        ∀ t ∈ Ioo 0 (τ x), (φ t ⟨σ x, hx⟩ : State) ∉ σ '' sectionDomain

def SaddlePeriodic (P : SectionState → SectionState) (n : ℕ) (p : SectionState) : Prop :=
  0 < n ∧ Function.IsPeriodicPt P n p ∧
    ∃ a b : ℝ, 0 < |a| ∧ |a| < 1 ∧ 1 < |b| ∧
      (jacobian 2 (P^[n]) p).charpoly = (X - C a) * (X - C b)

def ForwardDomain (D : Set SectionState) (P : SectionState → SectionState)
    (x : SectionState) : Prop :=
  ∀ k : ℕ, (P^[k]) x ∈ D

/-- Backward histories stay in the actual return domain, including intermediate iterates. -/
def UnstableSet (D : Set SectionState) (P : SectionState → SectionState)
    (n : ℕ) (p : SectionState) : Set SectionState :=
  {x | ∃ w : ℕ → SectionState, w 0 = x ∧
    (∀ k, (P^[n]) (w (k + 1)) = w k) ∧
    (∀ k j, j < n → (P^[j]) (w k) ∈ D) ∧ Tendsto w atTop (𝓝 p)}

noncomputable def basin (D : Set SectionState) (P : SectionState → SectionState)
    (A : Set SectionState) : Set SectionState :=
  {x | ForwardDomain D P x ∧
    Tendsto (fun k : ℕ => Metric.infDist ((P^[k]) x) A) atTop (𝓝 0)}

/-- Hénon-type means the page's dynamical characterization, without requiring an exact
quadratic Hénon polynomial. -/
def StrangeAttractor (D : Set SectionState) (P : SectionState → SectionState)
    (A : Set SectionState) : Prop :=
  IsCompact A ∧ A.Nonempty ∧ A ⊆ D ∧ P '' A = A ∧
    (∃ n p, p ∈ A ∧ SaddlePeriodic P n p ∧
      A = closure (UnstableSet D P n p)) ∧
    (∃ B : Set SectionState, IsOpen B ∧ B.Nonempty ∧ B ⊆ basin D P A) ∧
    0 < volume (basin D P A) ∧
    ∃ x ∈ A, closure (range (fun k : ℕ => (P^[k]) x)) = A ∧
      ∃ (v : SectionState) (L : ℝ), v ≠ 0 ∧ 0 < L ∧
        Tendsto (fun k : ℕ => Real.log ‖fderiv ℝ (P^[k]) x v‖ / (k : ℝ))
          atTop (𝓝 L)

def HasStrangeAttractor (f : VectorField) : Prop :=
  ∃ (D : Set SectionState) (P : SectionState → SectionState) (A : Set SectionState),
    FirstReturnMap f D P ∧ StrangeAttractor D P A

def FlowStableSet (φ : Flow ℝ cube) (q : State) : Set State :=
  {x | ∃ hx : x ∈ cube, Tendsto (fun t => (φ t ⟨x, hx⟩ : State)) atTop (𝓝 q)}

def FlowUnstableSet (φ : Flow ℝ cube) (q : State) : Set State :=
  {x | ∃ hx : x ∈ cube, Tendsto (fun t => (φ t ⟨x, hx⟩ : State)) atBot (𝓝 q)}

/-- Local stable and unstable points remain in the chosen equilibrium neighborhood
for their respective half-orbits. -/
def LocalStableSet (φ : Flow ℝ cube) (q : State) (R : ℝ) : Set State :=
  {x | ∃ hx : x ∈ cube,
    (∀ t : ℝ, 0 ≤ t → (φ t ⟨x, hx⟩ : State) ∈ Metric.ball q R) ∧
    Tendsto (fun t => (φ t ⟨x, hx⟩ : State)) atTop (𝓝 q)}

def LocalUnstableSet (φ : Flow ℝ cube) (q : State) (R : ℝ) : Set State :=
  {x | ∃ hx : x ∈ cube,
    (∀ t : ℝ, t ≤ 0 → (φ t ⟨x, hx⟩ : State) ∈ Metric.ball q R) ∧
    Tendsto (fun t => (φ t ⟨x, hx⟩ : State)) atBot (𝓝 q)}

/-- Traces are transported from C¹ families of embedded local invariant-manifold charts
through a common finite flight time. The stable label stays on one oriented branch;
the unstable labels vary C¹ along the graph on the section. -/
def ContinuedManifoldTraces (q : ℝ → State) (φ : ℝ → Flow ℝ cube)
    (σ : SectionState → State) (s : ℝ → SectionState) (h : ℝ × ℝ → ℝ)
    (r : ℝ) : Prop :=
  ∃ (S : ℝ × ℝ → State) (V : ℝ × SectionState → State)
      (a : ℝ → ℝ) (b : ℝ × ℝ → SectionState) (R T : ℝ),
    0 < R ∧ 0 < T ∧ ContDiff ℝ 1 S ∧ ContDiff ℝ 1 V ∧
    ContDiff ℝ 1 a ∧ ContDiff ℝ 1 b ∧
    ∀ lam ∈ Ioo (-r) r,
      S (lam, 0) = q lam ∧ V (lam, 0) = q lam ∧
      Topology.IsEmbedding (fun u : Ioo (-r) r => S (lam, u)) ∧
      Topology.IsEmbedding (fun u : Metric.ball (0 : SectionState) r => V (lam, u)) ∧
      (∀ u ∈ Ioo (-r) r,
        deriv (fun v => S (lam, v)) u ≠ 0 ∧
        S (lam, u) ∈ LocalStableSet (φ lam) (q lam) R) ∧
      (∀ u ∈ Metric.ball (0 : SectionState) r,
        Function.Injective (fderiv ℝ (fun v => V (lam, v)) u) ∧
        V (lam, u) ∈ LocalUnstableSet (φ lam) (q lam) R) ∧
      a lam ∈ Ioo 0 r ∧
      (∃ ha : S (lam, a lam) ∈ cube,
        (φ lam (-T) ⟨S (lam, a lam), ha⟩ : State) = σ (s lam)) ∧
      ∀ t ∈ Ioo (-r) r, b (lam, t) ∈ Metric.ball (0 : SectionState) r ∧
        b (lam, t) ≠ 0 ∧
        ∃ hb : V (lam, b (lam, t)) ∈ cube,
          (φ lam T ⟨V (lam, b (lam, t)), hb⟩ : State) = σ ![t, h (lam, t)]

/-- On an embedded transverse section, the stable manifold meets at `s lam`, while a
branch of the unstable manifold is the graph `t ↦ ![t, h (lam, t)]`. The signed gap
compares these actual manifold traces at the same first coordinate. At zero they meet
away from the continued equilibrium, and their gap unfolds with nonzero speed. -/
def GenericFamily (μ : ℝ) (g : ℝ → VectorField) : Prop :=
  ∃ (q : ℝ → State) (φ : ℝ → Flow ℝ cube) (r : ℝ)
      (sectionDomain : Set SectionState) (σ : SectionState → State)
      (s : ℝ → SectionState) (h : ℝ × ℝ → ℝ) (gap : ℝ → ℝ),
    0 < r ∧ r < 1 ∧ ContinuousOn q (Icc (-1) 1) ∧
    Admissible (g 0) ∧ ContinuedEquilibrium μ (g 0) (q 0) ∧ Homoclinic (g 0) (q 0) ∧
    (∀ lam ∈ Icc (-1) 1, q lam ∈ interior cube ∧ SaddleFocus (g lam) (q lam)) ∧
    IsOpen sectionDomain ∧ ContDiffOn ℝ 2 σ sectionDomain ∧
    Topology.IsEmbedding (fun x : sectionDomain => σ x) ∧
    (∀ x ∈ sectionDomain, σ x ∈ interior cube) ∧
    ContDiff ℝ 1 s ∧ ContDiff ℝ 1 h ∧ ContDiff ℝ 1 gap ∧
    ContinuedManifoldTraces q φ σ s h r ∧
    (∀ lam ∈ Ioo (-r) r, FlowSolves (g lam) (φ lam) ∧
      (∀ x ∈ sectionDomain,
        LinearIndependent ℝ
          ![fderiv ℝ σ x (Pi.single 0 1),
            fderiv ℝ σ x (Pi.single 1 1), g lam (σ x)]) ∧
      s lam ∈ sectionDomain ∧ s lam 0 ∈ Ioo (-r) r ∧
      σ (s lam) ∈ FlowStableSet (φ lam) (q lam) ∧
      (∀ t ∈ Ioo (-r) r,
        ![t, h (lam, t)] ∈ sectionDomain ∧
        σ ![t, h (lam, t)] ∈ FlowUnstableSet (φ lam) (q lam)) ∧
      gap lam = s lam 1 - h (lam, s lam 0)) ∧
    σ (s 0) ≠ q 0 ∧ gap 0 = 0 ∧ deriv gap 0 ≠ 0

/-- **Persistent strange attractors in a three-group polymatrix replicator (Theorem A).**
Assume a nonempty open interval in the interior-equilibrium parameter range satisfies
the numerical Facts 1–5 encoded in `NumericalFacts`. There is such an interval on which
every model field has, in every C² Whitney neighborhood among cube-preserving fields
on ℝ³, a C² family indexed by [-1,1], entirely contained in that neighborhood, that
generically unfolds a Shilnikov homoclinic cycle to the continuation of the model's
interior equilibrium. The family exhibits Hénon-type first-return strange attractors
on a measurable set of parameters of positive Lebesgue measure. Each attractor is the
closure of the unstable manifold of a hyperbolic saddle periodic point, has a basin
containing a nonempty open set and of positive measure, and has a dense orbit with a
positive Lyapunov exponent.

Conventions: Whitney neighborhoods bound derivatives of orders 0–2 on all of ℝ³ by
positive continuous tolerances; perturbation assumptions, equilibrium continuation,
and family continuity use these same bounds. Families have joint C² extensions in
parameter and state. `GenericFamily` uses the signed transverse coordinate distance
between the stable-manifold intersection and an unstable-manifold graph, with zero
gap and nonzero parameter derivative at zero. Their branches are continued via C¹
embedded local invariant-manifold charts and a common finite flight time, as encoded
in `ContinuedManifoldTraces`. The saddle-focus spectrum gives stable
dimension one, unstable dimension two, and `2 * u < s`. Lyapunov exponents are positive
finite limits of logarithmic derivative growth. The numerical facts are hypotheses,
not proved claims; Lemmas 1–5 supply context rather than further wanted declarations.

Source: T. Peixe and A. A. Rodrigues, "Persistent strange attractors in 3D polymatrix
replicators" (2021), Sections 3, 5 and 7,
https://doi.org/10.48550/arXiv.2103.11242. -/
public theorem_wanted persistent_strange_attractors
    (hFacts : ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ Ioo (-(2938 / 95 : ℝ)) 10 ∧
      ∀ μ ∈ Ioo a b, NumericalFacts μ) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ Ioo (-(2938 / 95 : ℝ)) 10 ∧
      (∀ μ ∈ Ioo a b, NumericalFacts μ) ∧
      ∀ μ ∈ Ioo a b, ∀ U : Set VectorField, C2Neighbourhood (vectorField μ) U →
        ∃ g : ℝ → VectorField,
          ContDiff ℝ 2 (fun z : ℝ × State => g z.1 z.2) ∧
          C2ContinuousOn g (Icc (-1) 1) ∧
          (∀ lam ∈ Icc (-1) 1, Admissible (g lam) ∧ g lam ∈ U) ∧ GenericFamily μ g ∧
          ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Icc (-1) 1 ∧ 0 < volume E ∧
            ∀ lam ∈ E, HasStrangeAttractor (g lam)

end WantedExt.Biology.PersistentStrangeAttractorsWanted
