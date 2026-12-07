/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic

@[expose] public section

namespace WantedExt.Biology.BarrierCertificateWanted

/-- **Barrier certificates invalidate biological models.** For the model `x' = f(x, p)`,
a barrier with strictly positive endpoint difference for every pair of measured states and
nonpositive derivative along the dynamics excludes every admissible constant parameter and
trajectory on the closed measurement interval.

Differentiability in state and time is expressed jointly for `B(·, p, ·)` at each relevant
point, with `p` fixed; no differentiability in `p` or continuity of the derivatives is required.
The spatial Fréchet derivative applied to `f(x, p)` and the time derivative are the two terms
of the joint derivative in direction `(f(x, p), 1)`. Integral curves use derivatives within
the closed interval, including one-sided derivatives at its endpoints.

Source: J. Anderson and A. Papachristodoulou, "On validation and invalidation of biological
models", BMC Bioinformatics (2009), Theorem 1. https://doi.org/10.1186/1471-2105-10-132 -/
theorem_wanted model_invalidated_of_barrier (n m : ℕ)
    (X X₁ Xₗ : Set (Fin n → ℝ)) (P : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (B : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (t₁ tₗ : ℝ) (ht : t₁ < tₗ)
    (hB : ∀ x ∈ X, ∀ p ∈ P, ∀ t ∈ Set.Icc t₁ tₗ,
      DifferentiableAt ℝ (fun y : (Fin n → ℝ) × ℝ => B y.1 p y.2) (x, t))
    (hsep : ∀ x₁ ∈ X₁, ∀ xₗ ∈ Xₗ, ∀ p ∈ P,
      0 < B xₗ p tₗ - B x₁ p t₁)
    (hnonpos : ∀ x ∈ X, ∀ p ∈ P, ∀ t ∈ Set.Icc t₁ tₗ,
      fderiv ℝ (fun y => B y p t) x (f x p) + deriv (fun s => B x p s) t ≤ 0) :
    ¬ ∃ p ∈ P, ∃ γ : ℝ → Fin n → ℝ,
      IsIntegralCurveOn γ (fun _ x => f x p) (Set.Icc t₁ tₗ) ∧
      Set.MapsTo γ (Set.Icc t₁ tₗ) X ∧ γ t₁ ∈ X₁ ∧ γ tₗ ∈ Xₗ

end WantedExt.Biology.BarrierCertificateWanted
