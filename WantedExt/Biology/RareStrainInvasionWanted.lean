/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! # Rare-strain invasion in consumer-resource models -/

@[expose] public section

namespace WantedExt.Biology.RareStrainInvasionWanted

open Filter Topology
open scoped Manifold

/-- Strain abundances and chemical concentrations in a finite consumer-resource model. -/
abbrev State (n m : ℕ) := (Fin n ⊕ Fin m) → ℝ

/-- The admissible states: those whose strain abundances are all nonnegative; the chemical
concentrations are unrestricted. -/
def admissibleStates (n m : ℕ) : Set (State n m) :=
  {q | ∀ σ : Fin n, 0 ≤ q (Sum.inl σ)}

/-- The vector field of the consumer-resource model: the abundance `N σ` of strain `σ` changes at
rate `N σ * (growth σ q - dilution σ)`, and the concentration of chemical `i` at rate
`influx i q - ∑ σ, N σ * uptake i σ q`. -/
def consumerResourceField {n m : ℕ} (growth : Fin n → State n m → ℝ)
    (dilution : Fin n → ℝ) (influx : Fin m → State n m → ℝ)
    (uptake : Fin m → Fin n → State n m → ℝ) (q : State n m) : State n m :=
  Sum.elim (fun σ => q (Sum.inl σ) * (growth σ q - dilution σ))
    (fun i => influx i q - ∑ σ, q (Sum.inl σ) * uptake i σ q)

/-- States of the resident system: abundances of the strains other than `τ`, and the chemical
concentrations. -/
abbrev ResidentState {n : ℕ} (m : ℕ) (τ : Fin n) :=
  ({σ : Fin n // σ ≠ τ} ⊕ Fin m) → ℝ

/-- Embed a resident state in the full system by setting the invader abundance to zero. -/
def boundaryState {n m : ℕ} (τ : Fin n) (r : ResidentState m τ) : State n m :=
  Sum.elim (fun σ => if h : σ = τ then 0 else r (Sum.inl ⟨σ, h⟩))
    (fun i => r (Sum.inr i))

/-- Restrict the full vector field to the resident coordinates at zero invader abundance. -/
def residentField {n m : ℕ} (τ : Fin n) (F : State n m → State n m)
    (r : ResidentState m τ) : ResidentState m τ :=
  Sum.elim (fun σ => F (boundaryState τ r) (Sum.inl σ.val))
    (fun i => F (boundaryState τ r) (Sum.inr i))

/-- Lyapunov stability of `q` relative to the allowed initial states `A`: for every `ε > 0` there
is `η > 0` such that, for every `T > 0`, every integral curve of `F` on `[0, T]` that starts in
`A` within `η` of `q` stays within `ε` of `q` on `[0, T]`. -/
def IsLyapunovStableOn {J : Type*} [Fintype J] (F : (J → ℝ) → J → ℝ)
    (A : Set (J → ℝ)) (q : J → ℝ) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ T > 0, ∀ u : ℝ → J → ℝ,
    IsMIntegralCurveOn (I := 𝓘(ℝ, J → ℝ)) u F (Set.Icc 0 T) →
    u 0 ∈ A → ‖u 0 - q‖ < η → ∀ t ∈ Set.Icc 0 T, ‖u t - q‖ < ε

/-- Local asymptotic stability of `q` relative to the allowed states `A`: `q ∈ A`, `F q = 0`,
`q` is Lyapunov stable relative to `A`, and there is `η > 0` such that from every `q₀ ∈ A` within
`η` of `q` some integral curve of `F` on `[0, ∞)` starts, and every integral curve of `F` on
`[0, ∞)` starting at `q₀` converges to `q`. -/
def IsLocallyAsymptoticallyStableOn {J : Type*} [Fintype J]
    (F : (J → ℝ) → J → ℝ) (A : Set (J → ℝ)) (q : J → ℝ) : Prop :=
  q ∈ A ∧ F q = 0 ∧ IsLyapunovStableOn F A q ∧
    ∃ η > 0, ∀ q₀ ∈ A, ‖q₀ - q‖ < η →
      (∃ u : ℝ → J → ℝ, u 0 = q₀ ∧
        IsMIntegralCurveOn (I := 𝓘(ℝ, J → ℝ)) u F (Set.Ici 0)) ∧
      ∀ u : ℝ → J → ℝ, u 0 = q₀ →
        IsMIntegralCurveOn (I := 𝓘(ℝ, J → ℝ)) u F (Set.Ici 0) → Tendsto u atTop (𝓝 q)

/-- Hyperbolicity means that the complexified Jacobian has no eigenvalue on the imaginary axis. -/
def IsHyperbolic {J : Type*} [Fintype J] [DecidableEq J]
    (F : (J → ℝ) → J → ℝ) (q : J → ℝ) : Prop :=
  ∀ μ : ℂ, Module.End.HasEigenvalue
    (Matrix.toLin' (Matrix.of fun i j =>
      (((fderiv ℝ F q) (Pi.single j 1)) i : ℂ))) μ → μ.re ≠ 0

/-- In a finite consumer-resource system with nonnegative abundances, positive dilution rates,
and continuously differentiable per capita growth, influx and uptake, let the resident
equilibrium obtained by omitting strain `τ` be hyperbolic and locally asymptotically stable.
Then the corresponding full boundary state is an equilibrium; it is not Lyapunov stable if its
invader growth exceeds the invader dilution, and it is locally asymptotically stable if growth
is strictly below dilution. Stability is relative to nonnegative strain abundances; chemical
coordinates are real. No conclusion is asserted at equality.

Source: E. Bakkeren, V. Piskovsky, M. N. Y. Lee, M. T. Jahn and K. R. Foster,
"Strain displacement in microbiomes via ecological competition", Nature Microbiology 10 (2025),
3122,
Results Eqs. (1)–(2), Supplementary Information Theorem 1, and Methods Eq. (3),
https://doi.org/10.1038/s41564-025-02162-w. -/
public theorem_wanted rareStrain_invasion_criterion (n m : ℕ) (τ : Fin n)
    (growth : Fin n → State n m → ℝ) (dilution : Fin n → ℝ)
    (influx : Fin m → State n m → ℝ) (uptake : Fin m → Fin n → State n m → ℝ)
    (hDilution : ∀ σ, 0 < dilution σ)
    (hGrowth : ∀ σ, ContDiff ℝ 1 (growth σ))
    (hInflux : ∀ i, ContDiff ℝ 1 (influx i))
    (hUptake : ∀ i σ, ContDiff ℝ 1 (uptake i σ))
    (r : ResidentState m τ)
    (hResident : IsLocallyAsymptoticallyStableOn
      (residentField τ (consumerResourceField growth dilution influx uptake))
      {r | ∀ σ : {σ : Fin n // σ ≠ τ}, 0 ≤ r (Sum.inl σ)} r)
    (hHyperbolic : IsHyperbolic
      (residentField τ (consumerResourceField growth dilution influx uptake)) r) :
    consumerResourceField growth dilution influx uptake (boundaryState τ r) = 0 ∧
    (dilution τ < growth τ (boundaryState τ r) →
      ¬ IsLyapunovStableOn (consumerResourceField growth dilution influx uptake)
        (admissibleStates n m) (boundaryState τ r)) ∧
    (growth τ (boundaryState τ r) < dilution τ →
      IsLocallyAsymptoticallyStableOn (consumerResourceField growth dilution influx uptake)
        (admissibleStates n m) (boundaryState τ r))

end WantedExt.Biology.RareStrainInvasionWanted
