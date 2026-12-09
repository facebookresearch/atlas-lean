/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Trace

/-! # Anisotropic Fourier conduction and nonnegative entropy production -/

namespace WantedExt.Physics

/-- On an open rigid solid in three-dimensional Euclidean space, let density, specific heat
capacity and temperature be positive, and let the real conductivity matrix depend on position.
Assume Fourier's constitutive law `q = -K ∇T`. Local energy conservation then gives
`ρ cᵥ ∂ₜT = div(K ∇T) + qdot`. The entropy flux is `q/T`, the entropy supply is `qdot/T`, and
conduction produces `σₛ = q · ∇(1/T) = -(q · ∇T)/T² = (∇T)ᵀK∇T/T²`.
At each position and time this quadratic production is nonnegative for every vector representing
an arbitrary temperature gradient if and only if `(K + Kᵀ)/2` is positive semidefinite.
For `K = k I₃` the criterion is exactly `k ≥ 0`; no symmetry assumption is made on `K`.

Spatial differentiability of temperature and heat flux, and time differentiability of
temperature, are the classical regularity conditions needed for these local identities.
Divergence is written as the trace of the spatial Fréchet derivative. All field conditions and
conclusions are restricted to the open solid; time ranges over the real numbers.

Sources: J. Fourier, *Théorie analytique de la chaleur* (Firmin Didot, 1822), English translation
by A. Freeman (Cambridge University Press, 1878); S. R. de Groot and P. Mazur,
*Non-Equilibrium Thermodynamics* (North-Holland, 1962; Dover, 1984), Chapter IV, Section 2;
L. D. Landau and E. M. Lifshitz, *Fluid Mechanics*, second edition (Pergamon Press, 1987),
Section 49, https://doi.org/10.1016/C2013-0-03799-1. -/
public theorem_wanted anisotropic_fourier_entropy_production
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (hΩ : IsOpen Ω)
    (ρ cᵥ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T qdot : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (K : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (q : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (hρ : ∀ x ∈ Ω, 0 < ρ x) (hcᵥ : ∀ x ∈ Ω, 0 < cᵥ x)
    (hT : ∀ x ∈ Ω, ∀ t, 0 < T x t)
    (hT_space : ∀ t, DifferentiableOn ℝ (fun x => T x t) Ω)
    (hT_time : ∀ x ∈ Ω, Differentiable ℝ (T x))
    (hq_space : ∀ t, DifferentiableOn ℝ (fun x => q x t) Ω)
    (hFourier : ∀ x ∈ Ω, ∀ t,
      q x t = -Matrix.toEuclideanLin (K x) (gradient (fun y => T y t) x)) :
    let div : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
        EuclideanSpace ℝ (Fin 3) → ℝ := fun f x =>
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (fderiv ℝ f x).toLinearMap
    let Jₛ : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun x t => (T x t)⁻¹ • q x t
    let rₛ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t => qdot x t / T x t
    let σₛ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t =>
      inner ℝ (q x t) (gradient (fun y => 1 / T y t) x)
    ∀ x ∈ Ω, ∀ t,
      Jₛ x t = (1 / T x t) • q x t ∧
      rₛ x t = qdot x t / T x t ∧
      (ρ x * cᵥ x * deriv (T x) t + div (fun y => q y t) x = qdot x t →
        ρ x * cᵥ x * deriv (T x) t =
          div (fun y => Matrix.toEuclideanLin (K y) (gradient (fun z => T z t) y)) x +
            qdot x t) ∧
      σₛ x t = -(inner ℝ (q x t) (gradient (fun y => T y t) x)) / (T x t) ^ 2 ∧
      σₛ x t = inner ℝ (gradient (fun y => T y t) x)
        (Matrix.toEuclideanLin (K x) (gradient (fun y => T y t) x)) / (T x t) ^ 2 ∧
      ((∀ g : EuclideanSpace ℝ (Fin 3),
          0 ≤ inner ℝ g (Matrix.toEuclideanLin (K x) g) / (T x t) ^ 2) ↔
        ((1 / 2 : ℝ) • (K x + (K x).transpose)).PosSemidef) ∧
      (∀ k : ℝ, K x = k • (1 : Matrix (Fin 3) (Fin 3) ℝ) →
        ((∀ g : EuclideanSpace ℝ (Fin 3),
          0 ≤ inner ℝ g (Matrix.toEuclideanLin (K x) g) / (T x t) ^ 2) ↔ 0 ≤ k))

end WantedExt.Physics
