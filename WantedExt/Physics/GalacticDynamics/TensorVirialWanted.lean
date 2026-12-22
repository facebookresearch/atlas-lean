/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Support

/-! # Chandrasekhar's tensor virial theorem -/

open MeasureTheory Set

namespace WantedExt.Physics.GalacticDynamics

@[expose] public section

/-- Newtonian potential `Φ_ρ(x) = -G ∫ ρ(y)/|x - y| dy`, the decaying solution of
`∇²Φ = 4πGρ`. -/
noncomputable def galVirialPotential (G : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -G * ∫ y, ρ y / ‖x - y‖

/-- Moment-of-inertia tensor `I_{jk} = ∫ ρ xⱼ xₖ d³x`. -/
noncomputable def galInertiaTensor (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (j k : Fin 3) : ℝ :=
  ∫ x, ρ x * x j * x k

/-- Potential-energy tensor `W_{jk} = -∫ ρ xⱼ ∂Φ_ρ/∂xₖ d³x`. -/
noncomputable def galPotentialTensor (G : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (j k : Fin 3) : ℝ :=
  -∫ x, ρ x * x j * fderiv ℝ (galVirialPotential G ρ) x (EuclideanSpace.single k 1)

/-- Spatial density `ρ(x) = ∫ f(x, v) d³v`. -/
noncomputable def galMomentDensity (f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ v, f (x, v)

/-- Mean velocity `v̄ⱼ(x) = ρ(x)⁻¹ ∫ vⱼ f(x, v) d³v`. -/
noncomputable def galMeanVelocity (f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) : ℝ :=
  (∫ v, v j * f (x, v)) / galMomentDensity f x

/-- Ordered kinetic-energy tensor `T_{jk} = ½ ∫ ρ v̄ⱼ v̄ₖ d³x`. -/
noncomputable def galKineticTensor (f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (j k : Fin 3) : ℝ :=
  (1 / 2) * ∫ x, galMomentDensity f x * galMeanVelocity f x j * galMeanVelocity f x k

/-- Velocity-dispersion tensor
`Π_{jk} = ∫ ρσ²_{jk} d³x = ∫∫ (vⱼ - v̄ⱼ)(vₖ - v̄ₖ) f d³v d³x`. -/
noncomputable def galDispersionTensor
    (f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ) (j k : Fin 3) : ℝ :=
  ∫ x, ∫ v, (v j - galMeanVelocity f x j) * (v k - galMeanVelocity f x k) * f (x, v)

end

/-- **Tensor virial theorem.** Let `f(t, x, v) ≥ 0` be a `C²` solution of the collisionless
Boltzmann equation `∂ₜf + v·∇ₓf - ∇Φ·∇ᵥf = 0` in its own potential `Φ = Φ_ρ`, with supports in a
fixed compact set on each bounded time interval. Then
1. `W_{jk} = -(G/2) ∫∫ ρ(x)ρ(x')(xⱼ - x'ⱼ)(xₖ - x'ₖ)/|x - x'|³`, `W` is symmetric, and its trace
   is the potential energy `-(G/2) ∫∫ ρρ'/|x - x'|`;
2. `½ d²I_{jk}/dt² = 2T_{jk} + Π_{jk} + W_{jk}` at every time;
3. in a steady state `2K_{jk} + W_{jk} = 0` with `K = T + ½Π`, hence `2K + W = 0` for the traces;
4. the same identity holds for a compactly supported `C²` self-gravitating Euler flow with
   density `ρ`, velocity `u` and pressure `p`, with `2T_{jk} = ∫ ρuⱼuₖ` and `Π_{jk} = δ_{jk}∫ p`.

Sources: J. Binney and S. Tremaine, *Galactic Dynamics*, 2nd ed. (Princeton University Press,
2008), Sections 2.1 and 4.8; S. Chandrasekhar, *Ellipsoidal Figures of Equilibrium* (Yale
University Press, 1969), chapter "The virial equations". -/
public theorem_wanted chandrasekhar_tensor_virial (G : ℝ) (hG : 0 < G) :
    (∀ (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (j k : Fin 3), Continuous ρ → HasCompactSupport ρ →
      galPotentialTensor G ρ j k = -(G / 2) * ∫ x, ∫ y,
        ρ x * ρ y * (x j - y j) * (x k - y k) / ‖x - y‖ ^ 3 ∧
      galPotentialTensor G ρ j k = galPotentialTensor G ρ k j ∧
      ∑ i, galPotentialTensor G ρ i i = -(G / 2) * ∫ x, ∫ y, ρ x * ρ y / ‖x - y‖) ∧
    (∀ f : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ 2 (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) =>
        f p.1 p.2) → (∀ t z, 0 ≤ f t z) →
      (∀ T : ℝ, ∃ K, IsCompact K ∧ ∀ t ∈ Icc (-T) T, Function.support (f t) ⊆ K) →
      (∀ t z, deriv (fun s => f s z) t + fderiv ℝ (f t) z
        (z.2, -gradient (galVirialPotential G (galMomentDensity (f t))) z.1) = 0) →
      (∀ (t : ℝ) (j k : Fin 3),
        (1 / 2) * deriv (deriv (fun s => galInertiaTensor (galMomentDensity (f s)) j k)) t =
          2 * galKineticTensor (f t) j k + galDispersionTensor (f t) j k +
            galPotentialTensor G (galMomentDensity (f t)) j k) ∧
      ((∀ t, f t = f 0) →
        (∀ j k : Fin 3, 2 * (galKineticTensor (f 0) j k + galDispersionTensor (f 0) j k / 2) +
          galPotentialTensor G (galMomentDensity (f 0)) j k = 0) ∧
        ∑ i, (2 * (galKineticTensor (f 0) i i + galDispersionTensor (f 0) i i / 2) +
          galPotentialTensor G (galMomentDensity (f 0)) i i) = 0)) ∧
    ∀ (ρ p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
      (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => ρ q.1 q.2) →
      ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => p q.1 q.2) →
      ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => u q.1 q.2) →
      (∀ T : ℝ, ∃ K, IsCompact K ∧ ∀ t ∈ Icc (-T) T,
        Function.support (ρ t) ⊆ K ∧ Function.support (p t) ⊆ K) →
      (∀ t x, deriv (fun s => ρ s x) t +
        ∑ i, fderiv ℝ (fun y => ρ t y * u t y i) x (EuclideanSpace.single i 1) = 0) →
      (∀ t x (j : Fin 3), ρ t x * (deriv (fun s => u s x j) t +
          ∑ i, u t x i * fderiv ℝ (fun y => u t y j) x (EuclideanSpace.single i 1)) =
        -fderiv ℝ (p t) x (EuclideanSpace.single j 1) -
          ρ t x * fderiv ℝ (galVirialPotential G (ρ t)) x (EuclideanSpace.single j 1)) →
      ∀ (t : ℝ) (j k : Fin 3),
        (1 / 2) * deriv (deriv (fun s => galInertiaTensor (ρ s) j k)) t =
          (∫ x, ρ t x * u t x j * u t x k) + (if j = k then ∫ x, p t x else 0) +
            galPotentialTensor G (ρ t) j k

end WantedExt.Physics.GalacticDynamics
