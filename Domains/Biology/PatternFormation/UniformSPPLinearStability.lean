/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PatternFormation.StrongTetherObstacleDensity
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Order.Bounds.Basic

/-! # Linear stability of a uniform self-propelled particle density: the model -/

@[expose] public section

namespace Domains.Biology.PatternFormation.UniformSPPLinearStability

open MeasureTheory Filter Laplacian
open WantedExt.Biology.StrongTetherObstacleDensityWanted
open scoped FourierTransform Convolution Topology

/-- **Admissible wave numbers.** `waveNumbers false` is `ℝ` and `waveNumbers true` is `2πℤ`. -/
noncomputable def waveNumbers (periodic : Bool) : Set ℝ :=
  if periodic then Set.range (fun l : ℤ => 2 * Real.pi * (l : ℝ)) else Set.univ

/-- **Fourier transform of a one-dimensional kernel.** Mathlib's Fourier transform of the complex
function `x ↦ φ (single 0 x)`, evaluated at `k / (2π)`. -/
noncomputable def kernelFourier (φ : Space 1 → ℝ) (k : ℝ) : ℂ :=
  𝓕 (fun x : ℝ => (φ (EuclideanSpace.single 0 x) : ℂ)) (k / (2 * Real.pi))

/-- **Noisy interaction weight.** `(1 - exp (-δ k²)) / δ * φ̂(k)²`. -/
noncomputable def noisyWeight (δ : ℝ) (φhat : ℝ → ℝ) (k : ℝ) : ℝ :=
  (1 - Real.exp (-δ * k ^ 2)) / δ * φhat k ^ 2

/-- **Noiseless interaction weight.** `(k * φ̂(k))²`. -/
def noiselessWeight (φhat : ℝ → ℝ) (k : ℝ) : ℝ :=
  (k * φhat k) ^ 2

/-- **Memory multiplier of the obstacle closure.** `ρ₀ γ² k⁴ φ̂(k)² / (ζ η)` at second order
(`true`), and `0` at first order (`false`). -/
noncomputable def memoryMultiplier (secondOrder : Bool)
    (ρ₀ ζ η γ : ℝ) (φhat : ℝ → ℝ) (k : ℝ) : ℝ :=
  if secondOrder then ρ₀ * γ ^ 2 / (ζ * η) * k ^ 4 * φhat k ^ 2 else 0

/-- **Growth rate of a plane-wave mode.** `(-i k c₁ + (ρ₀/ζ) k² ((γ/η) W(k) - μ)) / (1 + D(k))` for
a weight `W` and a memory multiplier `D`. -/
noncomputable def modeGrowth (ρ₀ ζ c₁ η γ μ : ℝ) (W D : ℝ → ℝ) (k : ℝ) : ℂ :=
  (-Complex.I * (k * c₁ : ℝ) +
    (ρ₀ / ζ * k ^ 2 * (γ / η * W k - μ) : ℝ)) / (1 + D k : ℝ)

/-- **Complex plane wave.** `ρ * exp (i k x + α t)`. -/
noncomputable def planeWave (ρ : ℂ) (k : ℝ) (α : ℂ) (x t : ℝ) : ℂ :=
  ρ * Complex.exp (Complex.I * (k * x : ℝ) + α * t)

/-- **Complexified first variation at a constant density.** At `(x, t)`, the derivative at `ε = 0`
of `F (ρ₀ + ε Re u)` plus `i` times the derivative at `ε = 0` of `F (ρ₀ + ε Im u)`. -/
noncomputable def firstVariation
    (F : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (ρ₀ : ℝ)
    (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (deriv (fun ε => F (fun y s => ρ₀ + ε * (u y s).re) x t) 0 : ℂ) +
    Complex.I * (deriv (fun ε => F (fun y s => ρ₀ + ε * (u y s).im) x t) 0 : ℂ)

/-- **Obstacle density closure.** The noisy or noiseless obstacle approximation of the smoothed
density `φ ⋆ q`; at first order (`secondOrder = false`) it adds `(γ²/η) ∂ₜΔ(φ ⋆ q) - (γ²/η²) *
quadraticCorrection (φ ⋆ q)`, removing the approximation's two `γ²` terms. -/
noncomputable def obstacleClosure (secondOrder noiseless : Bool)
    (η γ δ : ℝ) (φ : Space 1 → ℝ) (q : ℝ → ℝ → ℝ)
    (x : Space 1) (t : ℝ) : ℝ :=
  let r := smoothedDensity φ (fun z s => q (z 0) s)
  let a := if noiseless then noiselessApproximation η γ r x t
    else noisyApproximation η γ δ r x t
  if secondOrder then a else
    a + γ ^ 2 / η * deriv (fun s => (Δ (fun z => r z s)) x) t -
      γ ^ 2 / η ^ 2 * quadraticCorrection r x t

/-- **Residual of the one-dimensional SPP equation.** `∂ₜq + c₁ ∂ₓq - ζ⁻¹ ∂ₓ(μ q ∂ₓq + q ∂ₓ(φ ⋆
ρ_f))` at `(x, t)`. -/
noncomputable def sppResidual (ζ c₁ μ : ℝ) (φ : Space 1 → ℝ)
    (ρf : Space 1 → ℝ → ℝ) (q : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s => q x s) t + c₁ * deriv (fun y => q y t) x -
    ζ⁻¹ * deriv (fun y => μ * q y t * deriv (fun z => q z t) y +
      q y t * deriv (fun z => smoothedDensity φ ρf
        (EuclideanSpace.single 0 z) t) y) x

/-- **First variation of the obstacle closure.** The `firstVariation` at `ρ₀`, in the direction `u`,
of `obstacleClosure`. -/
noncomputable def obstacleVariation (secondOrder noiseless : Bool)
    (ρ₀ η γ δ : ℝ) (φ : Space 1 → ℝ) (u : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  firstVariation (fun q x t => obstacleClosure secondOrder noiseless η γ δ φ q
    (EuclideanSpace.single 0 x) t) ρ₀ u

/-- **Smoothing of a complex perturbation.** `φ ⋆ Re u + i (φ ⋆ Im u)`. -/
noncomputable def complexSmoothed (φ : Space 1 → ℝ)
    (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (smoothedDensity φ (fun z s => (u (z 0) s).re)
    (EuclideanSpace.single 0 x) t : ℂ) +
  Complex.I * (smoothedDensity φ (fun z s => (u (z 0) s).im)
    (EuclideanSpace.single 0 x) t : ℂ)

/-- **Residual of the linearized SPP equation.** `∂ₜu + c₁ ∂ₓu - (ρ₀/ζ)(μ ∂ₓ²u + ∂ₓ²(φ ⋆ v))` at
`(x, t)`. -/
noncomputable def linearizedResidual (ρ₀ ζ c₁ μ : ℝ) (φ : Space 1 → ℝ)
    (u v : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun s => u x s) t + (c₁ : ℂ) * deriv (fun y => u y t) x -
    (ρ₀ / ζ : ℝ) * ((μ : ℂ) * deriv (fun y => deriv (fun z => u z t) y) x +
      deriv (fun y => deriv (fun z => complexSmoothed φ v z t) y) x)

end Domains.Biology.PatternFormation.UniformSPPLinearStability
