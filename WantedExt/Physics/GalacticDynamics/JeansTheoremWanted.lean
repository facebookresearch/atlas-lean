/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Support

/-! # The Jeans theorems for collisionless equilibria -/

open MeasureTheory Set
open scoped ContDiff

namespace WantedExt.Physics.GalacticDynamics

@[expose] public section

/-- `φ` is the complete Hamiltonian flow of `H(x, v) = ½|v|² + Φ(x)` on phase space `ℝ³ × ℝ³`:
`φ 0 = id` and `d/dt φₜ(z) = (v, -∇Φ(x))` evaluated at `φₜ(z) = (x, v)`, for all `t ∈ ℝ`. -/
def galIsHamiltonianFlow (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (φ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ z, φ 0 z = z) ∧
  ∀ (t : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)),
    HasDerivAt (fun s => φ s z) ((φ t z).2, -gradient Φ (φ t z).1) t

/-- Streaming term of the steady collisionless Boltzmann equation,
`v·∇ₓf - ∇Φ·∇ᵥf = Df(x, v)·(v, -∇Φ(x))`. -/
noncomputable def galStreaming (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ f z (z.2, -gradient Φ z.1)

/-- Energy `E(x, v) = ½|v|² + Φ(x)`. -/
noncomputable def galEnergy (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖z.2‖ ^ 2 / 2 + Φ z.1

/-- Angular-momentum magnitude `|x × v| = √(|x|²|v|² - (x·v)²)`. -/
noncomputable def galAngMomNorm (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (‖z.1‖ ^ 2 * ‖z.2‖ ^ 2 - (inner ℝ z.1 z.2) ^ 2)

/-- Unit cube `[0, 1)³` of angle coordinates (the torus `𝕋³` with `θ` taken mod `1`). -/
def galAngleCube : Set (Fin 3 → ℝ) :=
  univ.pi fun _ => Ico 0 1

end

/-- **Jeans theorems.** Let `Φ` be `C²` with complete Hamiltonian flow `φ`.
1. A `C¹` function `f` is a steady solution `v·∇ₓf - ∇Φ·∇ᵥf = 0` iff `f ∘ φₜ = f` for all `t`;
   every `C¹` function `F(I₁, …, I_k)` of `C¹` integrals of motion is a steady solution.
2. If `Φ` is spherically symmetric, every `F(E, |L|)` is invariant along the flow, and for
   `f = F(E)` the velocity distribution at each point is isotropic: first moments vanish and
   `∫ vᵢvⱼ f dv = δᵢⱼ (1/3) ∫ |v|² f dv`.
3. (Strong form) On an open invariant region `R` with action-angle coordinates
   `ψ = (J, θ) : R → A × [0, 1)³` that are measure preserving and conjugate the flow to
   `θ ↦ θ + tω(J) (mod 1)`, with frequencies non-resonant for almost every `J`, every locally
   integrable weak steady solution agrees a.e. on `R` with a function of the actions alone.

Source: J. Binney and S. Tremaine, *Galactic Dynamics*, 2nd ed. (Princeton University Press,
2008), Section 4.2 (Jeans theorems) and Section 3.5 (angle-action variables). -/
public theorem_wanted jeans_theorem (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) (hΦ : ContDiff ℝ 2 Φ)
    (φ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (hφ : galIsHamiltonianFlow Φ φ) :
    (∀ f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 1 f →
      ((∀ z, galStreaming Φ f z = 0) ↔ ∀ t z, f (φ t z) = f z)) ∧
    (∀ (k : ℕ) (I : Fin k → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
      (F : (Fin k → ℝ) → ℝ), (∀ i, ContDiff ℝ 1 (I i)) →
      (∀ i t z, I i (φ t z) = I i z) → ContDiff ℝ 1 F →
      ∀ z, galStreaming Φ (fun w => F (fun i => I i w)) z = 0) ∧
    ((∃ Φr : ℝ → ℝ, ∀ x, Φ x = Φr ‖x‖) →
      (∀ (F : ℝ → ℝ → ℝ) (t : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)),
        F (galEnergy Φ (φ t z)) (galAngMomNorm (φ t z)) = F (galEnergy Φ z) (galAngMomNorm z)) ∧
      ∀ (F : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3),
        (∫ v : EuclideanSpace ℝ (Fin 3), v i * F (galEnergy Φ (x, v))) = 0 ∧
        (∫ v : EuclideanSpace ℝ (Fin 3), v i * v j * F (galEnergy Φ (x, v))) =
          if i = j then (1 / 3 : ℝ) * ∫ v : EuclideanSpace ℝ (Fin 3),
            ‖v‖ ^ 2 * F (galEnergy Φ (x, v)) else 0) ∧
    (∀ (R : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) (A : Set (Fin 3 → ℝ))
      (ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ) × (Fin 3 → ℝ))
      (freq : (Fin 3 → ℝ) → Fin 3 → ℝ)
      (f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ),
      IsOpen R → (∀ t, ∀ z ∈ R, φ t z ∈ R) → MeasurableSet A →
      InjOn ψ R → ψ '' R = A ×ˢ galAngleCube →
      MeasurePreserving ψ (volume.restrict R)
        ((volume.restrict A).prod (volume.restrict galAngleCube)) →
      (∀ t, ∀ z ∈ R, ψ (φ t z) =
        ((ψ z).1, fun i => Int.fract ((ψ z).2 i + t * freq (ψ z).1 i))) →
      (∀ᵐ J ∂(volume.restrict A), ∀ n : Fin 3 → ℤ, n ≠ 0 → ∑ i, (n i : ℝ) * freq J i ≠ 0) →
      LocallyIntegrableOn f R →
      (∀ g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ g →
        HasCompactSupport g → tsupport g ⊆ R → ∫ z, f z * galStreaming Φ g z = 0) →
      ∃ F : (Fin 3 → ℝ) → ℝ, f =ᵐ[volume.restrict R] fun z => F (ψ z).1)

end WantedExt.Physics.GalacticDynamics
