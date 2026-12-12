/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Vector thresholds and backward bifurcation in a stage-structured arboviral model

Abboubakar, Kamgang and Tieudjo's host-vector model has five human compartments, three adult-vector
compartments and aquatic egg, larva and pupa stages. It includes vaccination with waning immunity,
standard-incidence transmission, disease-induced human mortality, and four vector controls. The
source derives the vector net reproductive number, the disease basic reproduction number, stability
thresholds, endemic-equilibrium regimes, and a center-manifold criterion for backward versus forward
bifurcation. It also proves global disease-free stability for the corresponding mass-action model.

The state order below is `(Sₕ, Vₕ, Eₕ, Iₕ, Rₕ, Sᵥ, Eᵥ, Iᵥ, E, L, P)`. The main declaration states
Theorems 3.1, 3.2, 3.4, 3.5, 3.6 and 3.11. The phrase “zero, one or several” below threshold in
Theorem 3.5 is not a uniform conclusion for each parameter choice, so the declaration records the
source's definite claims: uniqueness without disease mortality and existence above threshold with
positive disease mortality. The backward branch records the source's below-threshold possibility.

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, “Backward bifurcation and control in
transmission dynamics of arboviral diseases”, Mathematical Biosciences 278 (2016), 100–129,
<https://doi.org/10.1016/j.mbs.2016.06.002>, system (3), equations (6)–(15), Theorems 3.1, 3.2,
3.4–3.6, 3.10–3.11 and Lemma 3.3.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.StageStructuredArboviralModelWanted

open Filter Set Topology
open scoped BigOperators Matrix

/-- The eleven model compartments, in the order
`(Sₕ, Vₕ, Eₕ, Iₕ, Rₕ, Sᵥ, Eᵥ, Iᵥ, E, L, P)`. -/
abbrev State := Fin 11 → ℝ

/-- Parameters of the stage-structured arboviral model (source Tables 2–3). -/
structure Params where
  Λh : ℝ
  μh : ℝ
  ξ : ℝ
  ω : ℝ
  ε : ℝ
  a : ℝ
  βhv : ℝ
  βvh : ℝ
  ηh : ℝ
  ηv : ℝ
  γh : ℝ
  γv : ℝ
  δ : ℝ
  σ : ℝ
  μv : ℝ
  cm : ℝ
  μb : ℝ
  s : ℝ
  l : ℝ
  θ : ℝ
  ΓE : ℝ
  ΓL : ℝ
  μE : ℝ
  μL : ℝ
  μP : ℝ
  η1 : ℝ
  η2 : ℝ
  α1 : ℝ
  α2 : ℝ

/-- Source-backed parameter hypotheses: demographic, transmission and stage-transition rates are
positive; removal and control rates are nonnegative; efficacy and infectiousness modifiers lie in
the ranges of Tables 2–3. -/
structure Params.Admissible (P : Params) : Prop where
  Λh_pos : 0 < P.Λh
  μh_pos : 0 < P.μh
  ξ_nonneg : 0 ≤ P.ξ
  ω_nonneg : 0 ≤ P.ω
  ε_nonneg : 0 ≤ P.ε
  ε_le_one : P.ε ≤ 1
  a_pos : 0 < P.a
  βhv_pos : 0 < P.βhv
  βvh_pos : 0 < P.βvh
  ηh_nonneg : 0 ≤ P.ηh
  ηh_le_one : P.ηh ≤ 1
  ηv_nonneg : 0 ≤ P.ηv
  ηv_le_one : P.ηv ≤ 1
  γh_pos : 0 < P.γh
  γv_pos : 0 < P.γv
  δ_nonneg : 0 ≤ P.δ
  σ_nonneg : 0 ≤ P.σ
  μv_pos : 0 < P.μv
  cm_nonneg : 0 ≤ P.cm
  μb_pos : 0 < P.μb
  s_pos : 0 < P.s
  l_pos : 0 < P.l
  θ_pos : 0 < P.θ
  ΓE_pos : 0 < P.ΓE
  ΓL_pos : 0 < P.ΓL
  μE_pos : 0 < P.μE
  μL_pos : 0 < P.μL
  μP_pos : 0 < P.μP
  η1_nonneg : 0 ≤ P.η1
  η2_nonneg : 0 ≤ P.η2
  α1_nonneg : 0 ≤ P.α1
  α1_lt_one : P.α1 < 1
  α2_pos : 0 < P.α2
  α2_le_one : P.α2 ≤ 1

/-- Replace the disease-induced death rate while leaving every other parameter fixed. -/
def Params.withDelta (P : Params) (d : ℝ) : Params :=
  { P with δ := d }

/-- Total human population `Nₕ = Sₕ + Vₕ + Eₕ + Iₕ + Rₕ`. -/
def humanTotal (x : State) : ℝ :=
  x 0 + x 1 + x 2 + x 3 + x 4

/-- Total adult female vector population `Nᵥ = Sᵥ + Eᵥ + Iᵥ`. -/
def adultVectorTotal (x : State) : ℝ :=
  x 5 + x 6 + x 7

/-- A biologically nonnegative state. -/
def IsNonnegative (x : State) : Prop :=
  ∀ i, 0 ≤ x i

/-- Standard-incidence force of infection from vectors to humans. -/
noncomputable def humanForce (P : Params) (βhv : ℝ) (x : State) : ℝ :=
  (1 - P.α1) * P.a * βhv * (P.ηv * x 6 + x 7) / humanTotal x

/-- Standard-incidence force of infection from humans to vectors. -/
noncomputable def vectorForce (P : Params) (x : State) : ℝ :=
  (1 - P.α1) * P.a * P.βvh * (P.ηh * x 2 + x 3) / humanTotal x

/-- The vector field of system (3), with `βhv` exposed as the bifurcation parameter. -/
noncomputable def fieldAtBeta (P : Params) (βhv : ℝ) (x : State) : State :=
  let lamH := humanForce P βhv x
  let lamV := vectorForce P x
  let Nv := adultVectorTotal x
  ![P.Λh + P.ω * x 1 - (lamH + P.ξ + P.μh) * x 0,
    P.ξ * x 0 - ((1 - P.ε) * lamH + P.ω + P.μh) * x 1,
    lamH * (x 0 + (1 - P.ε) * x 1) - (P.μh + P.γh) * x 2,
    P.γh * x 2 - (P.μh + P.δ + P.σ) * x 3,
    P.σ * x 3 - P.μh * x 4,
    P.θ * x 10 - lamV * x 5 - (P.μv + P.cm) * x 5,
    lamV * x 5 - (P.μv + P.γv + P.cm) * x 6,
    P.γv * x 6 - (P.μv + P.cm) * x 7,
    P.μb * (1 - x 8 / (P.α2 * P.ΓE)) * Nv - (P.s + P.μE + P.η1) * x 8,
    P.s * x 8 * (1 - x 9 / (P.α2 * P.ΓL)) - (P.l + P.μL + P.η2) * x 9,
    P.l * x 9 - (P.θ + P.μP) * x 10]

/-- The standard-incidence vector field at the parameter `P.βhv`. -/
noncomputable def field (P : Params) : State → State :=
  fieldAtBeta P P.βhv

/-- The mass-action version of system (3), with the divisions by `Nₕ` removed from both forces of
infection (source equation (22)). -/
noncomputable def massActionField (P : Params) (x : State) : State :=
  let lamH := (1 - P.α1) * P.a * P.βhv * (P.ηv * x 6 + x 7)
  let lamV := (1 - P.α1) * P.a * P.βvh * (P.ηh * x 2 + x 3)
  let Nv := adultVectorTotal x
  ![P.Λh + P.ω * x 1 - (lamH + P.ξ + P.μh) * x 0,
    P.ξ * x 0 - ((1 - P.ε) * lamH + P.ω + P.μh) * x 1,
    lamH * (x 0 + (1 - P.ε) * x 1) - (P.μh + P.γh) * x 2,
    P.γh * x 2 - (P.μh + P.δ + P.σ) * x 3,
    P.σ * x 3 - P.μh * x 4,
    P.θ * x 10 - lamV * x 5 - (P.μv + P.cm) * x 5,
    lamV * x 5 - (P.μv + P.γv + P.cm) * x 6,
    P.γv * x 6 - (P.μv + P.cm) * x 7,
    P.μb * (1 - x 8 / (P.α2 * P.ΓE)) * Nv - (P.s + P.μE + P.η1) * x 8,
    P.s * x 8 * (1 - x 9 / (P.α2 * P.ΓL)) - (P.l + P.μL + P.η2) * x 9,
    P.l * x 9 - (P.θ + P.μP) * x 10]

/-- The source's `k₂ = ω + μₕ`. -/
def k2 (P : Params) : ℝ := P.ω + P.μh
/-- The source's `k₃ = μₕ + γₕ`. -/
def k3 (P : Params) : ℝ := P.μh + P.γh
/-- The source's `k₄ = μₕ + δ + σ`. -/
def k4 (P : Params) : ℝ := P.μh + P.δ + P.σ
/-- The source's `k₅ = s + μE + η₁`. -/
def k5 (P : Params) : ℝ := P.s + P.μE + P.η1
/-- The source's `k₆ = l + μL + η₂`. -/
def k6 (P : Params) : ℝ := P.l + P.μL + P.η2
/-- The source's `k₇ = θ + μP`. -/
def k7 (P : Params) : ℝ := P.θ + P.μP
/-- The source's `k₈ = μᵥ + cₘ`. -/
def k8 (P : Params) : ℝ := P.μv + P.cm
/-- The source's `k₉ = μᵥ + γᵥ + cₘ`. -/
def k9 (P : Params) : ℝ := P.μv + P.γv + P.cm
/-- Effective egg carrying capacity `K_E = α₂ Γ_E`. -/
def eggCapacity (P : Params) : ℝ := P.α2 * P.ΓE
/-- Effective larval carrying capacity `K_L = α₂ Γ_L`. -/
def larvaCapacity (P : Params) : ℝ := P.α2 * P.ΓL

/-- Vector net reproductive number, source equation (7). -/
noncomputable def netReproduction (P : Params) : ℝ :=
  P.μb * P.θ * P.l * P.s / (k5 P * k6 P * k7 P * k8 P)

/-- The square `R₀²` of the standard-incidence basic reproduction number, source equation (8),
evaluated at an arbitrary vector-to-human transmission probability `βhv`. -/
noncomputable def basicReproductionSqAt (P : Params) (βhv : ℝ) : ℝ :=
  P.a ^ 2 * (1 - P.α1) ^ 2 * βhv * P.βvh * P.μh * k5 P * k6 P *
      (P.γh + k4 P * P.ηh) * (P.γv + k8 P * P.ηv) *
      (k2 P + (1 - P.ε) * P.ξ) * eggCapacity P * larvaCapacity P *
      (netReproduction P - 1) /
    (k3 P * k4 P * k8 P * k9 P * P.μb * P.Λh * (k2 P + P.ξ) *
      (k6 P * larvaCapacity P + P.s * eggCapacity P))

/-- The square `R₀²` at the model's transmission probability. -/
noncomputable def basicReproductionSq (P : Params) : ℝ :=
  basicReproductionSqAt P P.βhv

/-- The source's `R₁ = R₀²|_{δ=0}`. -/
noncomputable def reproductionNoDeathSq (P : Params) : ℝ :=
  basicReproductionSq (P.withDelta 0)

/-- The square `R_c² = ((μₕ + δ) / μₕ)² R₀²`, source equation (11). -/
noncomputable def criticalReproductionSq (P : Params) : ℝ :=
  ((P.μh + P.δ) / P.μh) ^ 2 * basicReproductionSq P

/-- The value `βhv*` for which `R₀² = 1`, source equation (12). -/
noncomputable def criticalBeta (P : Params) : ℝ :=
  k3 P * k4 P * k8 P * k9 P * P.μb * P.Λh * (k2 P + P.ξ) *
      (k6 P * larvaCapacity P + P.s * eggCapacity P) /
    (P.a ^ 2 * (1 - P.α1) ^ 2 * P.βvh * P.μh * k5 P * k6 P *
      (P.γh + k4 P * P.ηh) * (P.γv + k8 P * P.ηv) *
      (k2 P + (1 - P.ε) * P.ξ) * eggCapacity P * larvaCapacity P *
      (netReproduction P - 1))

/-- Human susceptible population at either disease-free equilibrium, source equation (6). -/
noncomputable def dfeSusceptible (P : Params) : ℝ :=
  P.Λh * k2 P / (P.μh * (k2 P + P.ξ))

/-- Human vaccinated population at either disease-free equilibrium, source equation (6). -/
noncomputable def dfeVaccinated (P : Params) : ℝ :=
  P.ξ * P.Λh / (P.μh * (k2 P + P.ξ))

/-- Adult vector population at the vector-positive disease-free equilibrium, source equation (6). -/
noncomputable def dfeAdultVectors (P : Params) : ℝ :=
  eggCapacity P * larvaCapacity P * k5 P * k6 P * (netReproduction P - 1) /
    (P.μb * (eggCapacity P * P.s + k6 P * larvaCapacity P))

/-- Pupae at the vector-positive disease-free equilibrium, source equation (6). -/
noncomputable def dfePupae (P : Params) : ℝ :=
  eggCapacity P * larvaCapacity P * k5 P * k6 P * k8 P *
      (netReproduction P - 1) /
    (P.μb * P.θ * (eggCapacity P * P.s + k6 P * larvaCapacity P))

/-- Larvae at the vector-positive disease-free equilibrium, source equation (6). -/
noncomputable def dfeLarvae (P : Params) : ℝ :=
  eggCapacity P * larvaCapacity P * k5 P * k6 P * k7 P * k8 P *
      (netReproduction P - 1) /
    (P.μb * P.θ * P.l * (eggCapacity P * P.s + k6 P * larvaCapacity P))

/-- Eggs at the vector-positive disease-free equilibrium, source equation (6). -/
noncomputable def dfeEggs (P : Params) : ℝ :=
  eggCapacity P * larvaCapacity P * k5 P * k6 P * k7 P * k8 P *
      (netReproduction P - 1) /
    (P.s * (P.μb * P.l * larvaCapacity P * P.θ +
      k5 P * k7 P * k8 P * eggCapacity P))

/-- The vector-free, disease-free equilibrium `𝓔₀`. -/
noncomputable def trivialEquilibrium (P : Params) : State :=
  ![dfeSusceptible P, dfeVaccinated P, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The vector-positive, disease-free equilibrium `𝓔₁`, source equation (6). -/
noncomputable def diseaseFreeEquilibrium (P : Params) : State :=
  ![dfeSusceptible P, dfeVaccinated P, 0, 0, 0, dfeAdultVectors P, 0, 0,
    dfeEggs P, dfeLarvae P, dfePupae P]

/-- The bounded feasible region `D` of Section 2.1. -/
def feasibleRegion (P : Params) : Set State :=
  {x | IsNonnegative x ∧ humanTotal x ≤ P.Λh / P.μh ∧ x 8 ≤ eggCapacity P ∧
    x 9 ≤ larvaCapacity P ∧ x 10 ≤ P.l * larvaCapacity P / k7 P ∧
    adultVectorTotal x ≤ P.θ * P.l * larvaCapacity P / (k7 P * k8 P)}

/-- The region `G ⊆ D` used in Theorem 3.4. -/
def globalDiseaseFreeRegion (P : Params) : Set State :=
  {x | x ∈ feasibleRegion P ∧ P.Λh / (P.μh + P.δ) ≤ humanTotal x}

/-- The region `D₃ ⊆ D` used for the mass-action model, including the source's bound
`Sᵥ ≤ Nᵥ⁰`. -/
def massActionRegion (P : Params) : Set State :=
  {x | x ∈ feasibleRegion P ∧ x 5 ≤ dfeAdultVectors P}

/-- A forward solution of the autonomous field `F` on `[0, ∞)`. -/
def IsForwardSolution (F : State → State) (x : ℝ → State) : Prop :=
  IsIntegralCurveOn x (fun _ => F) (Ici 0)

/-- Positive invariance of a state set for a vector field. -/
def IsPositivelyInvariant (F : State → State) (D : Set State) : Prop :=
  ∀ x : ℝ → State, IsForwardSolution F x → x 0 ∈ D → ∀ t, 0 ≤ t → x t ∈ D

/-- A trajectory approaches a set: every neighborhood of the set eventually contains it. -/
def ApproachesSet (x : ℝ → State) (D : Set State) : Prop :=
  ∀ ε > 0, ∀ᶠ t in atTop, ∃ y ∈ D, dist (x t) y < ε

/-- Lyapunov stability relative to a state set. -/
def IsLyapunovStableOn (F : State → State) (D : Set State) (e : State) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → State, IsForwardSolution F x → x 0 ∈ D →
    dist (x 0) e < δ → ∀ t, 0 ≤ t → dist (x t) e < ε

/-- Local asymptotic stability relative to a state set. -/
def IsLocallyAsymptoticallyStableOn (F : State → State) (D : Set State) (e : State) : Prop :=
  IsLyapunovStableOn F D e ∧ ∃ δ > 0, ∀ x : ℝ → State,
    IsForwardSolution F x → x 0 ∈ D → dist (x 0) e < δ → Tendsto x atTop (𝓝 e)

/-- Global asymptotic stability relative to a state set. -/
def IsGloballyAsymptoticallyStableOn (F : State → State) (D : Set State) (e : State) : Prop :=
  IsLyapunovStableOn F D e ∧ ∀ x : ℝ → State,
    IsForwardSolution F x → x 0 ∈ D → Tendsto x atTop (𝓝 e)

/-- Instability relative to a state set. -/
def IsUnstableOn (F : State → State) (D : Set State) (e : State) : Prop :=
  ¬ IsLyapunovStableOn F D e

/-- An endemic equilibrium has nonnegative compartments, vanishing field, and strictly positive
exposed and infectious human and vector compartments. -/
def IsEndemicEquilibriumAt (P : Params) (βhv : ℝ) (x : State) : Prop :=
  IsNonnegative x ∧ fieldAtBeta P βhv x = 0 ∧ 0 < x 2 ∧ 0 < x 3 ∧ 0 < x 6 ∧ 0 < x 7

/-- An endemic equilibrium at the model's transmission parameter. -/
def IsEndemicEquilibrium (P : Params) (x : State) : Prop :=
  IsEndemicEquilibriumAt P P.βhv x

/-- Partial derivative `∂f/∂xᵢ` at `x`. -/
noncomputable def partialDeriv (f : State → ℝ) (i : Fin 11) (x : State) : ℝ :=
  deriv (fun t : ℝ => f (Function.update x i t)) (x i)

/-- Second partial derivative `∂²f/∂xᵢ∂xⱼ` at `x`. -/
noncomputable def secondPartial (f : State → ℝ) (i j : Fin 11) (x : State) : ℝ :=
  deriv (fun s : ℝ => partialDeriv f j (Function.update x i s)) (x i)

/-- Mixed derivative `∂²fₖ/∂xᵢ∂βhv` at `(x, βhv)`. -/
noncomputable def mixedPartialBeta (P : Params) (k i : Fin 11) (x : State) (βhv : ℝ) : ℝ :=
  deriv (fun s : ℝ => deriv (fun b : ℝ => fieldAtBeta P b (Function.update x i s) k) βhv)
    (x i)

/-- Jacobian of the field at `(x, βhv)`. -/
noncomputable def jacobian (P : Params) (x : State) (βhv : ℝ) : Matrix (Fin 11) (Fin 11) ℝ :=
  Matrix.of fun k i => partialDeriv (fun y => fieldAtBeta P βhv y k) i x

/-- Center-manifold quadratic coefficient `𝓐₁`, source equation (14). -/
noncomputable def bifurcationA1 (P : Params) (v w : State) : ℝ :=
  ∑ k, ∑ i, ∑ j, v k * w i * w j *
    secondPartial (fun y => fieldAtBeta P (criticalBeta P) y k) i j
      (diseaseFreeEquilibrium P)

/-- Center-manifold transversality coefficient `𝓐₂`, source equation (14). -/
noncomputable def bifurcationA2 (P : Params) (v w : State) : ℝ :=
  ∑ k, ∑ i, v k * w i *
    mixedPartialBeta P k i (diseaseFreeEquilibrium P) (criticalBeta P)

/-- The zero eigenvalue of a matrix is simple. -/
def HasSimpleZeroEigenvalue (J : Matrix (Fin 11) (Fin 11) ℝ) : Prop :=
  ∃ q : Polynomial ℝ, Matrix.charpoly J = Polynomial.X * q ∧ Polynomial.eval 0 q ≠ 0

/-- A backward bifurcation: endemic equilibria approach the disease-free equilibrium from
`βhv < βhv*`. -/
def HasBackwardBifurcation (P : Params) : Prop :=
  ∃ e : ℝ → State, Tendsto e (𝓝[<] (criticalBeta P)) (𝓝 (diseaseFreeEquilibrium P)) ∧
    ∀ᶠ βhv in 𝓝[<] (criticalBeta P), IsEndemicEquilibriumAt P βhv (e βhv)

/-- A forward bifurcation: endemic equilibria approach the disease-free equilibrium from
`βhv > βhv*`. -/
def HasForwardBifurcation (P : Params) : Prop :=
  ∃ e : ℝ → State, Tendsto e (𝓝[>] (criticalBeta P)) (𝓝 (diseaseFreeEquilibrium P)) ∧
    ∀ᶠ βhv in 𝓝[>] (criticalBeta P), IsEndemicEquilibriumAt P βhv (e βhv)

/-- The square of the mass-action reproduction number, source equation (23). -/
noncomputable def massActionReproductionSq (P : Params) : ℝ :=
  (P.a * (1 - P.α1) * P.βhv * P.Λh * (P.γh + k4 P * P.ηh) *
      ((1 - P.ε) * P.ξ + k2 P) /
      (P.μh * k3 P * k4 P * (P.ξ + k2 P))) *
    (P.a * (1 - P.α1) * P.βvh * (P.γv + k8 P * P.ηv) * P.θ * dfePupae P /
      (k8 P ^ 2 * k9 P))

/-- **Vector net reproduction, disease thresholds and backward bifurcation** (Abboubakar,
Kamgang and Tieudjo 2016, Theorems 3.1, 3.2, 3.4–3.6 and 3.11). For admissible parameters:

1. Every nonnegative solution approaches the feasible region `D`, which is positively invariant; if
   `𝓝 ≤ 1`, the vector-free equilibrium is globally asymptotically stable on `D`.
2. If `𝓝 > 1`, the vector-free equilibrium is unstable. The vector-positive disease-free
equilibrium is locally asymptotically stable when `R₀ < 1`, and globally asymptotically stable on
`G` when `R₀ < R_c < 1`.
3. With `δ = 0`, there is a unique endemic equilibrium exactly above `R₁ = 1`; with `δ > 0`, at
least one endemic equilibrium exists above `R₀ = 1`.
4. At `βhv*`, the Jacobian has a simple zero eigenvalue. For left and right zero-eigenvectors with
the source's positive orientation, `𝓐₂ > 0`; `𝓐₁ > 0` gives a backward bifurcation and `𝓐₁ < 0`
a forward bifurcation.
5. For mass-action incidence, the vector-positive disease-free equilibrium is globally
asymptotically stable on `D₃` when `R₀,m < 1`.

The declarations use squares of the nonnegative reproduction numbers, so comparisons with `1` are
equivalent to the source's comparisons for `R₀`, `R_c` and `R₀,m`.

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, “Backward bifurcation and control in
transmission dynamics of arboviral diseases”, Mathematical Biosciences 278 (2016), 100–129,
<https://doi.org/10.1016/j.mbs.2016.06.002>, system (3), equations (6)–(15), Theorems 3.1, 3.2,
3.4–3.6 and 3.10–3.11. -/
theorem_wanted thresholds_endemicEquilibria_and_bifurcation (P : Params) (hP : P.Admissible) :
    field P (trivialEquilibrium P) = 0 ∧
    (1 < netReproduction P →
      field P (diseaseFreeEquilibrium P) = 0 ∧
      massActionField P (diseaseFreeEquilibrium P) = 0 ∧
      basicReproductionSqAt P (criticalBeta P) = 1) ∧
    (∀ x : ℝ → State, IsForwardSolution (field P) x → IsNonnegative (x 0) →
      ApproachesSet x (feasibleRegion P)) ∧
    IsPositivelyInvariant (field P) (feasibleRegion P) ∧
    (netReproduction P ≤ 1 →
      IsGloballyAsymptoticallyStableOn (field P) (feasibleRegion P) (trivialEquilibrium P)) ∧
    (1 < netReproduction P →
      IsUnstableOn (field P) (feasibleRegion P) (trivialEquilibrium P)) ∧
    (1 < netReproduction P → basicReproductionSq P < 1 →
      IsLocallyAsymptoticallyStableOn (field P) (feasibleRegion P)
        (diseaseFreeEquilibrium P)) ∧
    (1 < netReproduction P → basicReproductionSq P < criticalReproductionSq P →
      criticalReproductionSq P < 1 →
      IsGloballyAsymptoticallyStableOn (field P) (globalDiseaseFreeRegion P)
        (diseaseFreeEquilibrium P)) ∧
    (1 < netReproduction P → P.δ = 0 →
      (1 < reproductionNoDeathSq P → ∃! x, IsEndemicEquilibrium P x) ∧
      (reproductionNoDeathSq P ≤ 1 → ¬ ∃ x, IsEndemicEquilibrium P x)) ∧
    (1 < netReproduction P → 0 < P.δ → 1 < basicReproductionSq P →
      ∃ x, IsEndemicEquilibrium P x) ∧
    (1 < netReproduction P →
      HasSimpleZeroEigenvalue
        (jacobian P (diseaseFreeEquilibrium P) (criticalBeta P)) ∧
      ∀ v w : State,
        v ᵥ* jacobian P (diseaseFreeEquilibrium P) (criticalBeta P) = 0 →
        jacobian P (diseaseFreeEquilibrium P) (criticalBeta P) *ᵥ w = 0 →
        0 < v 7 → 0 < w 7 → 0 < w 10 →
        0 < bifurcationA2 P v w ∧
          (0 < bifurcationA1 P v w → HasBackwardBifurcation P) ∧
          (bifurcationA1 P v w < 0 → HasForwardBifurcation P)) ∧
    (1 < netReproduction P → massActionReproductionSq P < 1 →
      IsGloballyAsymptoticallyStableOn (massActionField P) (massActionRegion P)
        (diseaseFreeEquilibrium P))

end WantedExt.Biology.Epidemiology.StageStructuredArboviralModelWanted
