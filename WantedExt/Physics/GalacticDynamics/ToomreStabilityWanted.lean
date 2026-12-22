/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Toomre's local axisymmetric stability criterion -/

open Set Filter Topology

namespace WantedExt.Physics.GalacticDynamics

@[expose] public section

/-- Potential `Φ₁(x, z) = -(2πGS₁/|k|) cos(kx) e^{-|k||z|}` of a tightly wound surface-density
wave `S₁ cos(kx)` in a razor-thin disk. -/
noncomputable def galWavePotential (G S₁ k x z : ℝ) : ℝ :=
  -(2 * Real.pi * G * S₁ / |k|) * Real.cos (k * x) * Real.exp (-|k| * |z|)

/-- Fluid-disk WKB dispersion relation `ω²(k) = κ² - 2πGS|k| + c_s²k²`. -/
noncomputable def galFluidDispersion (G S κ cs k : ℝ) : ℝ :=
  κ ^ 2 - 2 * Real.pi * G * S * |k| + cs ^ 2 * k ^ 2

/-- Modified Bessel function `I₀(χ) = (1/π) ∫₀^π e^{χ cos τ} dτ`. -/
noncomputable def galBesselI0 (χ : ℝ) : ℝ :=
  1 / Real.pi * ∫ τ in (0 : ℝ)..Real.pi, Real.exp (χ * Real.cos τ)

/-- Toomre reduction factor
`𝓕(s, χ) = (1 - s²)/sin(πs) ∫₀^π e^{-χ(1 + cos τ)} sin(sτ) sin τ dτ`. -/
noncomputable def galReductionFactor (s χ : ℝ) : ℝ :=
  (1 - s ^ 2) / Real.sin (Real.pi * s) *
    ∫ τ in (0 : ℝ)..Real.pi, Real.exp (-χ * (1 + Real.cos τ)) * Real.sin (s * τ) * Real.sin τ

/-- Zero-frequency reduction factor `𝓕(0, χ) = (1 - e^{-χ} I₀(χ))/χ`. -/
noncomputable def galReductionFactorZero (χ : ℝ) : ℝ :=
  (1 - Real.exp (-χ) * galBesselI0 χ) / χ

/-- Toomre's constant `2π sup_{χ > 0} (1 - e^{-χ} I₀(χ))/√χ` (numerically `≈ 3.36`). -/
noncomputable def galToomreConstant : ℝ :=
  2 * Real.pi * ⨆ χ : Ioi (0 : ℝ), (1 - Real.exp (-(χ : ℝ)) * galBesselI0 χ) / Real.sqrt χ

end

/-- **Toomre's stability criterion.** For a razor-thin disk with surface density `S > 0` and
epicyclic frequency `κ > 0`:
0. the tightly wound wave potential satisfies Laplace's equation off the plane and the jump
   `∂_zΦ₁(0⁺) - ∂_zΦ₁(0⁻) = 4πGS₁ cos(kx)`, so `Φ₁ = -2πGS₁/|k|` in the plane;
1. (fluid) `ω²(k) = κ² - 2πGS|k| + c_s²k² > 0` for all `k ≠ 0` iff `Q = c_sκ/(πGS) > 1`; at
   `Q = 1` the minimum `ω² = 0` occurs exactly at `|k| = πGS/c_s²`;
2. (stellar) `𝓕(s, χ) → 𝓕(0, χ)` as `s → 0`, and the marginal condition
   `κ² > 2πGS|k| 𝓕(0, k²σ_R²/κ²)` holds for every `k ≠ 0` iff `σ_Rκ/(c GS) > 1`, where
   `c = 2π sup_χ (1 - e^{-χ}I₀(χ))/√χ` satisfies `|c - 3.36| < 0.005`.

Sources: A. Toomre, "On the gravitational stability of a disk of stars", Astrophys. J. 139
(1964), 1217–1238, <https://doi.org/10.1086/147861>; J. Binney and S. Tremaine, *Galactic
Dynamics*, 2nd ed. (Princeton University Press, 2008), Section 6.2 and Appendix K. -/
public theorem_wanted toomre_stability_criterion (G S κ : ℝ) (hG : 0 < G) (hS : 0 < S)
    (hκ : 0 < κ) :
    (∀ S₁ k x z : ℝ, k ≠ 0 → z ≠ 0 →
      deriv (fun y => deriv (fun y' => galWavePotential G S₁ k y' z) y) x +
        deriv (fun w => deriv (fun w' => galWavePotential G S₁ k x w') w) z = 0) ∧
    (∀ S₁ k x : ℝ, k ≠ 0 →
      Tendsto (fun z => deriv (fun w => galWavePotential G S₁ k x w) z) (𝓝[>] 0)
          (𝓝 (2 * Real.pi * G * S₁ * Real.cos (k * x))) ∧
        Tendsto (fun z => deriv (fun w => galWavePotential G S₁ k x w) z) (𝓝[<] 0)
          (𝓝 (-(2 * Real.pi * G * S₁ * Real.cos (k * x))))) ∧
    (∀ cs : ℝ, 0 < cs →
      ((∀ k : ℝ, k ≠ 0 → 0 < galFluidDispersion G S κ cs k) ↔
        1 < cs * κ / (Real.pi * G * S)) ∧
      (cs * κ / (Real.pi * G * S) = 1 →
        (∀ k : ℝ, 0 ≤ galFluidDispersion G S κ cs k) ∧
        ∀ k : ℝ, k ≠ 0 →
          (galFluidDispersion G S κ cs k = 0 ↔ |k| = Real.pi * G * S / cs ^ 2))) ∧
    (∀ χ : ℝ, 0 < χ →
      Tendsto (fun s => galReductionFactor s χ) (𝓝[≠] 0) (𝓝 (galReductionFactorZero χ))) ∧
    |galToomreConstant - 3.36| < 0.005 ∧
    ∀ σR : ℝ, 0 < σR →
      ((∀ k : ℝ, k ≠ 0 →
        2 * Real.pi * G * S * |k| * galReductionFactorZero (k ^ 2 * σR ^ 2 / κ ^ 2) < κ ^ 2) ↔
        1 < σR * κ / (galToomreConstant * G * S))

end WantedExt.Physics.GalacticDynamics
