/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Jeans instability of a uniform self-gravitating medium -/

namespace WantedExt.Physics

open scoped BigOperators

/-- The plane-wave phase `exp (i (k · x - ω t))`, with real spatial coordinates and complex
frequency. -/
@[expose] public noncomputable def jeansPlaneWave (k : EuclideanSpace ℝ (Fin 3)) (ω : ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.exp (Complex.I * ((inner ℝ k x : ℂ) - ω * (t : ℂ)))

/-- The density, velocity and potential plane waves with amplitudes `C`, `V` and `P` satisfy
linearized continuity, momentum and Poisson equations everywhere. Spatial derivatives use the
standard Euclidean coordinate vectors; the velocity is represented by its three complex
components. The background potential is set to zero by the Jeans swindle. -/
@[expose] public noncomputable def JeansPlaneWaveSolves (G ρ₀ cₛ : ℝ)
    (k : EuclideanSpace ℝ (Fin 3)) (ω C : ℂ) (V : Fin 3 → ℂ) (P : ℂ) : Prop :=
  let ρ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ := fun t x => C * jeansPlaneWave k ω t x
  let v : ℝ → EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ :=
    fun t x j => V j * jeansPlaneWave k ω t x
  let Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ := fun t x => P * jeansPlaneWave k ω t x
  ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
    deriv (fun s => ρ s x) t + (ρ₀ : ℂ) *
        (∑ j : Fin 3, fderiv ℝ (fun y => v t y j) x (EuclideanSpace.single j 1)) = 0 ∧
    (∀ j : Fin 3, deriv (fun s => v s x j) t =
      -((cₛ ^ 2 / ρ₀ : ℝ) : ℂ) * fderiv ℝ (ρ t) x (EuclideanSpace.single j 1) -
        fderiv ℝ (Φ t) x (EuclideanSpace.single j 1)) ∧
    Laplacian.laplacian (Φ t) x = ((4 * Real.pi * G : ℝ) : ℂ) * ρ t x

/-- Jeans instability for a uniform static barotropic medium with positive gravitational
constant `G`, background density `ρ₀` and sound speed `cₛ`. For a nonzero real wavevector `k` and
nonzero complex density amplitude `C`, velocity and potential amplitudes solving the linearized
Euler–Poisson system exist exactly when `ω² = cₛ² ‖k‖² - 4πGρ₀`, including `ω = 0`. Every solution
has `P = -4πGC / ‖k‖²`; when `ω ≠ 0`, its velocity is `ωC k / (ρ₀ ‖k‖²)`.

Set `kJ = sqrt (4πGρ₀) / cₛ`. Above `kJ` the two real frequencies give periodic density modes
with constant magnitude. Below `kJ` there is a growing mode with frequency `iγ`, where
`γ = sqrt (4πGρ₀ - cₛ² ‖k‖²) > 0`, and temporal factor `exp (γt)`. Equivalently the wavelength
`2π / ‖k‖` exceeds the Jeans length `lambdaJ = 2π / kJ = sqrt (πcₛ² / (Gρ₀))`. The Jeans mass in the
convention `MJ = (4/3)πρ₀lambdaJ³` equals `(4/3)πρ₀ (πcₛ² / (Gρ₀))^(3/2)`, with real exponent.

The background potential is set to zero (the Jeans swindle), and only the perturbation Poisson
equation is imposed.

Source: MIT OpenCourseWare, *8.902 Astrophysics II*, Fall 2004, lecture notes, Section 1.12,
“Stability: Jeans mass and spiral structure”, Eqs. (1.174)–(1.186), for the perturbation equations,
the scalar dispersion relation and the length and mass convention; the notes do not construct the
vector amplitudes for the converse direction.
https://ocw.mit.edu/courses/8-902-astrophysics-ii-fall-2004/ -/
public theorem_wanted jeans_instability (G ρ₀ cₛ : ℝ) (hG : 0 < G) (hρ₀ : 0 < ρ₀)
    (hcₛ : 0 < cₛ) (k : EuclideanSpace ℝ (Fin 3)) (hk : k ≠ 0) (ω C : ℂ) (hC : C ≠ 0) :
    let kJ : ℝ := Real.sqrt (4 * Real.pi * G * ρ₀) / cₛ
    let lambdaJ : ℝ := 2 * Real.pi / kJ
    let MJ : ℝ := (4 / 3 : ℝ) * Real.pi * ρ₀ * lambdaJ ^ 3
    ((∃ (V : Fin 3 → ℂ) (P : ℂ), JeansPlaneWaveSolves G ρ₀ cₛ k ω C V P) ↔
      ω ^ 2 = ((cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀ : ℝ) : ℂ)) ∧
    (∀ (V : Fin 3 → ℂ) (P : ℂ), JeansPlaneWaveSolves G ρ₀ cₛ k ω C V P →
      P = -((4 * Real.pi * G : ℝ) : ℂ) * C / ((‖k‖ ^ 2 : ℝ) : ℂ) ∧
      (ω ≠ 0 → ∀ j : Fin 3,
        V j = (ω * C / ((ρ₀ * ‖k‖ ^ 2 : ℝ) : ℂ)) * (k j : ℂ))) ∧
    (kJ < ‖k‖ →
      let Ω : ℝ := Real.sqrt (cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀)
      0 < Ω ∧
      (∀ ω' : ℂ,
        (∃ (V : Fin 3 → ℂ) (P : ℂ), JeansPlaneWaveSolves G ρ₀ cₛ k ω' C V P) ↔
          ω' = (Ω : ℂ) ∨ ω' = -(Ω : ℂ)) ∧
      (∀ ω' : ℂ, ω' = (Ω : ℂ) ∨ ω' = -(Ω : ℂ) →
        ∀ x : EuclideanSpace ℝ (Fin 3),
          Function.Periodic (fun t : ℝ => C * jeansPlaneWave k ω' t x)
            (2 * Real.pi / Ω) ∧
          ∀ t : ℝ, ‖C * jeansPlaneWave k ω' t x‖ = ‖C‖)) ∧
    (‖k‖ < kJ →
      let γ : ℝ := Real.sqrt (4 * Real.pi * G * ρ₀ - cₛ ^ 2 * ‖k‖ ^ 2)
      0 < γ ∧
      ∃ (V : Fin 3 → ℂ) (P : ℂ),
        JeansPlaneWaveSolves G ρ₀ cₛ k (Complex.I * (γ : ℂ)) C V P ∧
        (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
          jeansPlaneWave k (Complex.I * (γ : ℂ)) t x =
            jeansPlaneWave k (Complex.I * (γ : ℂ)) 0 x * (Real.exp (γ * t) : ℂ)) ∧
        (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
          ‖C * jeansPlaneWave k (Complex.I * (γ : ℂ)) t x‖ = ‖C‖ * Real.exp (γ * t))) ∧
    lambdaJ = Real.sqrt (Real.pi * cₛ ^ 2 / (G * ρ₀)) ∧
    (lambdaJ < 2 * Real.pi / ‖k‖ ↔ ‖k‖ < kJ) ∧
    MJ = (4 / 3 : ℝ) * Real.pi * ρ₀ *
      (Real.pi * cₛ ^ 2 / (G * ρ₀)) ^ (3 / 2 : ℝ)

end WantedExt.Physics
