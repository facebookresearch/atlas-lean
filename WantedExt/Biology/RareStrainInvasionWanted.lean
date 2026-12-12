/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.ConsumerResourceInvasion
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! # Rare-strain invasion in consumer-resource models -/

@[expose] public section

namespace WantedExt.Biology.RareStrainInvasionWanted

open Filter Topology
open scoped Manifold
open Domains.Biology.Ecology.ConsumerResourceInvasion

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
Results Eqs. (1)–(2) and Supplementary Information Theorem 1,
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
