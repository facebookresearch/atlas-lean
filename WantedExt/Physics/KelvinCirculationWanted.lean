/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Kelvin's circulation theorem -/

open Set

namespace WantedExt.Physics

/-- In an inviscid incompressible fluid on an open set `U ⊆ ℝ³` and an open time interval `J`,
let the velocity `v`, pressure `p`, and body-force potential `Φ` be jointly `C¹`, with constant
density `ρ > 0`, satisfying Euler's momentum equation and zero spatial divergence. If `X` follows
the fluid, starts at the identity at `t₀ ∈ J`, and transports a continuous closed piecewise `C¹`
curve `γ` inside `U` throughout an interval `I ⊆ J` containing `t₀`, then the circulation
`Γ t = ∫ s in 0..1, ⟪v (X t (γ s)) t, ∂ₛ(X t (γ s))⟫` is constant on `I`.

Piecewise `C¹` means `C¹` on each closed subinterval of a finite strictly increasing partition
of `[0, 1]`; tangents need not match at the joins. The parameter derivative is taken within
`[0, 1]`. Its values at the finitely many corners do not affect the integral. Particle paths are
required on `I` only for labels on the initial curve; derivatives within `I` allow endpoints and
singleton intervals. Spatial divergence is the sum of the diagonal entries of the spatial
Fréchet derivative in the standard orthonormal basis of `ℝ³`.

Source: D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, Section 2.2.2,
"Kelvin's Circulation Theorem", p. 29, with Euler equation (2.6) of Section 2.1; published as
*Fluid Mechanics*, Lectures on Theoretical Physics, Volume 4, Cambridge University Press. -/
public theorem_wanted kelvin_circulation_constant
    (U : Set (EuclideanSpace ℝ (Fin 3))) (hU : IsOpen U)
    (J : Set ℝ) (hJ : IsOpen J) (hJInterval : J.OrdConnected)
    (ρ : ℝ) (hρ : 0 < ρ)
    (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p Φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (hv : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => v z.1 z.2) (U ×ˢ J))
    (hp : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => p z.1 z.2) (U ×ˢ J))
    (hΦ : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => Φ z.1 z.2) (U ×ˢ J))
    (hEuler : ∀ x ∈ U, ∀ t ∈ J,
      deriv (fun τ => v x τ) t + fderiv ℝ (fun y => v y t) x (v x t) =
        -(ρ⁻¹ • gradient (fun y => p y t) x) - gradient (fun y => Φ y t) x)
    (hIncompressible : ∀ x ∈ U, ∀ t ∈ J,
      (∑ i : Fin 3, (fderiv ℝ (fun y => v y t) x (EuclideanSpace.single i 1)) i) = 0)
    (t₀ : ℝ) (ht₀ : t₀ ∈ J)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (hγContinuous : ContinuousOn γ (Icc 0 1))
    (hγU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U)
    (hγClosed : γ 0 = γ 1)
    (hγC1 : ∃ (n : ℕ) (a : Fin (n + 1) → ℝ),
      StrictMono a ∧ a 0 = 0 ∧ a (Fin.last n) = 1 ∧
        ∀ i : Fin n, ContDiffOn ℝ 1 γ (Icc (a i.castSucc) (a i.succ)))
    (I : Set ℝ) (hIInterval : I.OrdConnected) (hIJ : I ⊆ J) (ht₀I : t₀ ∈ I)
    (X : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hXInitial : ∀ a ∈ U, X t₀ a = a)
    (hX : ∀ s ∈ Icc (0 : ℝ) 1,
      IsIntegralCurveOn (fun t => X t (γ s)) (fun t x => v x t) I)
    (hXU : ∀ t ∈ I, ∀ s ∈ Icc (0 : ℝ) 1, X t (γ s) ∈ U) :
    let C : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun t s => X t (γ s)
    let Γ : ℝ → ℝ := fun t =>
      ∫ s in (0 : ℝ)..1, inner ℝ (v (C t s) t) (derivWithin (C t) (Icc 0 1) s)
    ∀ t ∈ I, Γ t = Γ t₀

end WantedExt.Physics
