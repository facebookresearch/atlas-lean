/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import MathlibExt.Geometry.Manifold.SmoothBoundary

/-!
# Identification of growth rates from weighted boundary flux in a coupled population system
-/

@[expose] public section

namespace WantedExt.Biology.CoupledPopulationGrowthRateWanted

open Filter MeasureTheory
open scoped Topology ContDiff Gradient Manifold NNReal
open Laplacian

abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)
abbrev Field (N : ℕ) := Space N × ℝ → ℝ

/-- The space-time cylinder, including the final time. -/
def cylinder (N : ℕ) (Ω : Set (Space N)) (T : ℝ) : Set (Space N × ℝ) :=
  Ω ×ˢ Set.Ioc 0 T

/-- A bound for the supremum norm and the uniform spatial and temporal Hölder seminorms.
The temporal exponent is half the spatial exponent. -/
def HasParabolicHolderBound (N : ℕ) (S : Set (Space N × ℝ)) (γ : ℝ≥0)
    (C : ℝ≥0) (f : Field N) : Prop :=
  (∀ z ∈ S, ‖f z‖ ≤ C) ∧
  (∀ t, HolderOnWith C γ (fun x => f (x, t)) {x | (x, t) ∈ S}) ∧
  (∀ x, HolderOnWith C (γ / 2) (fun t => f (x, t)) {t | (x, t) ∈ S})

/-- Membership in the anisotropic space `C^{γ,γ/2}` on a cylinder. -/
def ParabolicHolderOn (N : ℕ) (S : Set (Space N × ℝ)) (γ : ℝ≥0)
    (f : Field N) : Prop :=
  ∃ C : ℝ≥0, HasParabolicHolderBound N S γ C f

/-- The outward unit normal is the normalized gradient of a local defining function
whose negative sublevel set is the domain. -/
def IsOutwardUnitNormal (N : ℕ) (Ω : Set (Space N)) (ν : Space N → Space N) : Prop :=
  ∀ x ∈ frontier Ω, ∃ (U : Set (Space N)) (ρ : Space N → ℝ),
    Manifold.IsLocalDefiningFunction 𝓘(ℝ, Space N) Ω x U ρ ∧
      ν x = ‖∇ ρ x‖⁻¹ • ∇ ρ x

/-- Nonnegative, nonzero Hölder weights with compact support inside the observed cylinder.
Support and compactness refer only to the restriction of the weight to that cylinder. -/
def IsObservationWeight (N : ℕ) (Λ : Set (Space N)) (T : ℝ) (γ : ℝ≥0)
    (w : Field N) : Prop :=
  ParabolicHolderOn N (cylinder N Λ T) γ w ∧
  (∀ z ∈ cylinder N Λ T, 0 ≤ w z) ∧
  (∃ z ∈ cylinder N Λ T, w z ≠ 0) ∧
  IsCompact (closure (Function.support w ∩ cylinder N Λ T)) ∧
  closure (Function.support w ∩ cylinder N Λ T) ⊆ cylinder N Λ T

/-- Last time at which the observation weight is nonzero anywhere on the boundary patch. -/
noncomputable def observationHorizon (N : ℕ) (Λ : Set (Space N)) (T : ℝ)
    (w : Field N) : ℝ :=
  sSup {t | t ∈ Set.Ioc 0 T ∧ ∃ x ∈ Λ, w (x, t) ≠ 0}

/-- Positive interaction inputs converging to zero in the parabolic Hölder norm.
Natural indices `0,1,...` represent the source's indices `1,2,...`. -/
def IsAdmissibleInteraction (N : ℕ) (Ω : Set (Space N)) (T : ℝ) (γ : ℝ≥0)
    (a : ℕ → Field N) : Prop :=
  (∀ s, ParabolicHolderOn N (cylinder N Ω T) γ (a s) ∧
    ∀ z ∈ cylinder N Ω T, 0 < a s z) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, ∃ C : ℝ≥0,
    (C : ℝ) < ε ∧ HasParabolicHolderBound N (cylinder N Ω T) γ C (a s)

/-- Positive Hölder source inputs whose linear span is dense in `L²(D_T)`.
The measure is space-time Lebesgue measure restricted to the cylinder. -/
def IsAdmissibleSource (N : ℕ) (Ω : Set (Space N)) (T : ℝ) (γ : ℝ≥0)
    (q : ℕ → Field N) : Prop :=
  (∀ n, ParabolicHolderOn N (cylinder N Ω T) γ (q n) ∧
    ∀ z ∈ cylinder N Ω T, 0 < q n z) ∧
  ∃ hq : ∀ n, MemLp (q n) 2 (volume.restrict (cylinder N Ω T)),
    (Submodule.span ℝ (Set.range (fun n => (hq n).toLp (q n)))).topologicalClosure = ⊤

/-- Classical regularity away from the initial corner: joint `C¹` up to the spatial
boundary, spatial `C²` in the interior, and continuous second spatial derivatives there.
Continuity at the initial time supplies the initial trace. -/
def IsClassicalDensity (N : ℕ) (Ω : Set (Space N)) (T : ℝ) (u : Field N) : Prop :=
  ContinuousOn u (closure Ω ×ˢ Set.Icc 0 T) ∧
  ContDiffOn ℝ 1 u (closure Ω ×ˢ Set.Ioc 0 T) ∧
  (∀ t ∈ Set.Ioc 0 T, ContDiffOn ℝ 2 (fun x => u (x, t)) Ω) ∧
  ContinuousOn (fun z => fderiv ℝ (fderiv ℝ (fun x => u (x, z.2))) z.1)
    (cylinder N Ω T)

/-- The mixed interaction polynomial `P_M(u, m) = Σ_{k=1}^{M} u^k m^{M-k+1}` shared by both
population equations. -/
noncomputable def mixedInteraction (M : ℕ) (u m : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 M, u ^ k * m ^ (M - k + 1)

/-- Positive classical solutions of the coupled population system, with zero lateral
boundary values and zero initial values. The system is
`∂_t u - d₁ Δu + α·∇u = l u + a₁ (-u² - P_M(u, m)) + q₁` and
`∂_t m - d₂ Δm + β·∇m = v m + a₂ (-m² - P_M(u, m)) + q₂` in `Ω × (0,T]`, where `P_M` is the
mixed interaction polynomial. The final-time derivative is taken from within
`(0,T]`; the drift term is the spatial differential applied to the constant drift vector. -/
def IsPopulationSolution (N : ℕ) (Ω : Set (Space N)) (T d₁ d₂ : ℝ)
    (α β : Space N) (M : ℕ) (l v a₁ a₂ q₁ q₂ u m : Field N) : Prop :=
  IsClassicalDensity N Ω T u ∧ IsClassicalDensity N Ω T m ∧
  (∀ z ∈ cylinder N Ω T, 0 < u z ∧ 0 < m z) ∧
  (∀ x ∈ frontier Ω, ∀ t ∈ Set.Ioc 0 T, u (x, t) = 0 ∧ m (x, t) = 0) ∧
  (∀ x ∈ Ω, u (x, 0) = 0 ∧ m (x, 0) = 0) ∧
  ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
    derivWithin (fun s => u (x, s)) (Set.Ioc 0 T) t -
        d₁ * Δ (fun y => u (y, t)) x + fderiv ℝ (fun y => u (y, t)) x α =
      l (x, t) * u (x, t) +
        a₁ (x, t) * (-((u (x, t)) ^ 2) - mixedInteraction M (u (x, t)) (m (x, t))) +
        q₁ (x, t) ∧
    derivWithin (fun s => m (x, s)) (Set.Ioc 0 T) t -
        d₂ * Δ (fun y => m (y, t)) x + fderiv ℝ (fun y => m (y, t)) x β =
      v (x, t) * m (x, t) +
        a₂ (x, t) * (-((m (x, t)) ^ 2) - mixedInteraction M (u (x, t)) (m (x, t))) +
        q₂ (x, t)

/-- Spatial outward normal derivative, computed using the trace from the domain closure. -/
noncomputable def normalDerivative (N : ℕ) (Ω : Set (Space N))
    (ν : Space N → Space N) (u : Field N) (z : Space N × ℝ) : ℝ :=
  fderivWithin ℝ (fun x => u (x, z.2)) (closure Ω) z.1 (ν z.1)

/-- Surface measure on the observation patch times Lebesgue measure on `(0,T]`.
Normalized Euclidean Hausdorff measure gives the usual `(N-1)`-dimensional surface measure. -/
noncomputable def fluxMeasure (N : ℕ) (Λ : Set (Space N)) (T : ℝ) :
    Measure (Space N × ℝ) :=
  ((Measure.euclideanHausdorffMeasure (N - 1)).restrict Λ).prod
    (volume.restrict (Set.Ioc 0 T))

/-- The weighted boundary flux `∫_{Λ×(0,T]} (∂u/∂ν) w dS dt` of `u` with observation weight `w`,
taken with respect to the flux measure, with no normalisation. -/
noncomputable def averageFlux (N : ℕ) (Ω Λ : Set (Space N)) (T : ℝ)
    (ν : Space N → Space N) (w u : Field N) : ℝ :=
  ∫ z, normalDerivative N Ω ν u z * w z ∂fluxMeasure N Λ T

/-- **Unique identification from average boundary flux, with observation horizons.**
For a bounded connected smooth domain, positive diffusivities, constant drifts, and the
coupled population system, equal weighted fluxes on admissible positive input sequences
identify the negative growth coefficients before the respective weights' last observation
times. If both horizons equal `T`, both coefficients agree throughout `Ω × (0,T]`.

The Hölder exponent satisfies `0 < γ < 1`. Interaction inputs converge in the parabolic
Hölder norm; source inputs are complete in `L²`. The solution families are the positive
classical solutions with homogeneous initial and boundary data (existence and uniqueness
are supplied by the source's Theorem 3.2). Their regularity is expressed away from the
initial corner. Flux integrability records that the boundary measurements are well-defined.
Hölder continuity includes the final time, permitting the full-horizon refinement at `t = T`.
No recovery beyond a weight's observation horizon is asserted.

Source: M.-H. Ding, H. Liu and G.-H. Zheng, "On inverse problems for several coupled PDE
systems arising in mathematical biology", Journal of Mathematical Biology 87 (2023), 86,
system (1.1), measurements (1.2)–(1.3), Definitions 4.1–4.2 and Theorem 4.1,
https://doi.org/10.1007/s00285-023-02021-4.
The source states recovery on all of `D_T`; here it is restricted to the observed times,
as coefficients changed only after observation ends leave every earlier flux unchanged. -/
public theorem_wanted growthRates_eq_of_averageFlux_eq
    (N : ℕ) (hN : 1 ≤ N) (Ω Λ : Set (Space N))
    (hΩ : Manifold.HasSmoothBoundary 𝓘(ℝ, Space N) Ω)
    (hbounded : Bornology.IsBounded Ω) (hconnected : IsConnected Ω)
    (hΛ : Λ ⊆ frontier Ω) (hΛne : Λ.Nonempty)
    (hΛopen : IsOpen {x : frontier Ω | (x : Space N) ∈ Λ})
    (T : ℝ) (hT : 0 < T) (γ : ℝ≥0) (hγpos : 0 < γ) (hγlt : γ < 1)
    (d₁ d₂ : ℝ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (α β : Space N)
    (M : ℕ) (hM : 1 ≤ M) (ν : Space N → Space N)
    (hν : IsOutwardUnitNormal N Ω ν)
    (l₁ v₁ l₂ v₂ : Field N)
    (hl₁ : ParabolicHolderOn N (cylinder N Ω T) γ l₁)
    (hv₁ : ParabolicHolderOn N (cylinder N Ω T) γ v₁)
    (hl₂ : ParabolicHolderOn N (cylinder N Ω T) γ l₂)
    (hv₂ : ParabolicHolderOn N (cylinder N Ω T) γ v₂)
    (hnegative : ∀ z ∈ cylinder N Ω T,
      l₁ z < 0 ∧ v₁ z < 0 ∧ l₂ z < 0 ∧ v₂ z < 0)
    (h g : Field N) (hh : IsObservationWeight N Λ T γ h)
    (hg : IsObservationWeight N Λ T γ g)
    (a₁ a₂ q₁ q₂ : ℕ → Field N)
    (ha₁ : IsAdmissibleInteraction N Ω T γ a₁)
    (ha₂ : IsAdmissibleInteraction N Ω T γ a₂)
    (hq₁ : IsAdmissibleSource N Ω T γ q₁)
    (hq₂ : IsAdmissibleSource N Ω T γ q₂)
    (u₁ m₁ u₂ m₂ : ℕ → ℕ → Field N)
    (hsolution₁ : ∀ s n, IsPopulationSolution N Ω T d₁ d₂ α β M
      l₁ v₁ (a₁ s) (a₂ s) (q₁ n) (q₂ n) (u₁ s n) (m₁ s n))
    (hsolution₂ : ∀ s n, IsPopulationSolution N Ω T d₁ d₂ α β M
      l₂ v₂ (a₁ s) (a₂ s) (q₁ n) (q₂ n) (u₂ s n) (m₂ s n))
    (hfluxIntegrable : ∀ s n,
      Integrable (fun z => normalDerivative N Ω ν (u₁ s n) z * h z) (fluxMeasure N Λ T) ∧
      Integrable (fun z => normalDerivative N Ω ν (u₂ s n) z * h z) (fluxMeasure N Λ T) ∧
      Integrable (fun z => normalDerivative N Ω ν (m₁ s n) z * g z) (fluxMeasure N Λ T) ∧
      Integrable (fun z => normalDerivative N Ω ν (m₂ s n) z * g z) (fluxMeasure N Λ T))
    (hF : ∀ s n, averageFlux N Ω Λ T ν h (u₁ s n) = averageFlux N Ω Λ T ν h (u₂ s n))
    (hG : ∀ s n, averageFlux N Ω Λ T ν g (m₁ s n) = averageFlux N Ω Λ T ν g (m₂ s n)) :
    Set.EqOn l₁ l₂ (Ω ×ˢ Set.Ioo 0 (observationHorizon N Λ T h)) ∧
    Set.EqOn v₁ v₂ (Ω ×ˢ Set.Ioo 0 (observationHorizon N Λ T g)) ∧
    (observationHorizon N Λ T h = T → observationHorizon N Λ T g = T →
      Set.EqOn l₁ l₂ (cylinder N Ω T) ∧ Set.EqOn v₁ v₂ (cylinder N Ω T))

end WantedExt.Biology.CoupledPopulationGrowthRateWanted
