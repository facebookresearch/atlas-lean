/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhyslibExt.Chemistry.SpeedOfSoundIdealGas
public import PhyslibExt.FluidDynamics.PerfectGasPorts

open Filter Set Topology

namespace WantedExt.Physics

/-- **Mach-number scaling of density fluctuations and the incompressible limit.**
Let `P` be C² on a positive open density interval containing `ρ₀`, with
`c₀ = √(P'(ρ₀)) > 0`. For `0 ≤ m < δ`, a C¹ streamline `s ∈ [0, 1]` has density
`r m s` and velocity `v m s` in a finite-dimensional real inner product space.
Its stagnation endpoint is `(ρ₀, 0)`, its moving speed is `U(m) = c₀ m`, and
its force-free steady Euler equation projected onto the streamline is
`⟪v, v'⟫ + P'(r) r' / r = 0`. Select the reference branch `r m 1 → ρ₀`.
Writing `ρ(m) = r m 1`, `p(m) = P(ρ(m))`, and `p₀ = P(ρ₀)`, Bernoulli gives
`U² / 2 + ∫ ρ₀..ρ, P'(z) / z = 0`; the relative density and normalized pressure
changes are `-m² / 2 + O(m⁴)` and tend to zero as `m → 0⁺`.

For the perfect-gas isentrope `P(z) = p₀ (z / ρ₀)^γ`, `γ > 1`, the exact
ambient-Mach density ratio is `(1 - (γ - 1) m² / 2)^(1 / (γ - 1))` whenever
`m² < 2 / (γ - 1)`, with fourth-order coefficient `(2 - γ) / 8` and remainder
`O(m⁶)`. In local Mach number `M = U / √(P'(ρ))`, the ratio is
`(1 + (γ - 1) M² / 2)^(-1 / (γ - 1))`, with fourth-order coefficient `γ / 8`
and remainder `O(M⁶)`. These refine the stagnation-density and ideal-gas
sound-speed results in the imported prerequisite modules.

Divergence is the trace of the spatial derivative. At any fixed spatial point,
steady continuity, the reference density branch, a speed bound `‖u‖ ≤ U`, and
`‖Dρ‖ = O(ρ₀ m² / L)` imply `div u = O(m² U / L)` and `L div u / U → 0`.
The spatial derivative bound is an additional scale hypothesis: density amplitude
alone does not control its derivative. For unsteady families, also assume
`∂ₜρ = O(ρ₀ m² ω)`, `ω ≥ 0`, and acoustic compactness `ω L / c₀ → 0`;
unsteady continuity then gives `div u = O(m² (U / L + ω))` and the same
normalized divergence limit. All asymptotics use the right-hand filter at zero.

Sources: G. K. Batchelor, *An Introduction to Fluid Dynamics*, Cambridge University
Press (1967), Section 3.6, pp. 164–169, https://doi.org/10.1017/CBO9780511800955;
L. D. Landau and E. M. Lifshitz, *Fluid Mechanics*, 2nd ed., Pergamon Press (1987),
Section 10, pp. 24–26. -/
public theorem_wanted mach_number_density_scaling
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (a b ρ₀ c₀ δ : ℝ) (ha : 0 ≤ a) (hρ₀ : ρ₀ ∈ Ioo a b)
    (hc₀ : 0 < c₀) (hδ : 0 < δ)
    (P : ℝ → ℝ) (hP : ContDiffOn ℝ 2 P (Ioo a b))
    (hSound : c₀ = Real.sqrt (deriv P ρ₀))
    (r : ℝ → ℝ → ℝ) (v : ℝ → ℝ → E)
    (hr : ∀ m ∈ Ico 0 δ, ContDiffOn ℝ 1 (r m) (Icc 0 1))
    (hv : ∀ m ∈ Ico 0 δ, ContDiffOn ℝ 1 (v m) (Icc 0 1))
    (hDomain : ∀ m ∈ Ico 0 δ, ∀ s ∈ Icc 0 1, r m s ∈ Ioo a b)
    (hStagnation : ∀ m ∈ Ico 0 δ, r m 0 = ρ₀ ∧ v m 0 = 0)
    (hSpeed : ∀ m ∈ Ico 0 δ, ‖v m 1‖ = c₀ * m)
    (hEuler : ∀ m ∈ Ico 0 δ, ∀ s ∈ Ioo 0 1,
      inner ℝ (v m s) (deriv (v m) s) +
        deriv P (r m s) / r m s * deriv (r m) s = 0)
    (hBranch : Tendsto (fun m => r m 1) (𝓝[>] 0) (𝓝 ρ₀)) :
    let ρ : ℝ → ℝ := fun m => r m 1
    let U : ℝ → ℝ := fun m => c₀ * m
    let p : ℝ → ℝ := fun m => P (ρ m)
    let p₀ : ℝ := P ρ₀
    let div : (E → E) → E → ℝ := fun w x =>
      LinearMap.trace ℝ E (fderiv ℝ w x).toLinearMap
    (∀ m ∈ Ico 0 δ, U m ^ 2 / 2 +
      (∫ z in ρ₀..ρ m, deriv P z / z) = 0) ∧
    (fun m => (ρ m - ρ₀) / ρ₀ + m ^ 2 / 2) =O[𝓝[>] 0]
      (fun m : ℝ => m ^ 4) ∧
    (fun m => (p m - p₀) / (ρ₀ * c₀ ^ 2) + m ^ 2 / 2) =O[𝓝[>] 0]
      (fun m : ℝ => m ^ 4) ∧
    Tendsto (fun m => (ρ m - ρ₀) / ρ₀) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun m => (p m - p₀) / (ρ₀ * c₀ ^ 2)) (𝓝[>] 0) (𝓝 0) ∧
    (∀ γ : ℝ, 1 < γ → 0 < p₀ →
      (∀ z ∈ Ioo a b, P z = p₀ * Real.rpow (z / ρ₀) γ) →
      let M : ℝ → ℝ := fun m => U m / Real.sqrt (deriv P (ρ m))
      (∀ m ∈ Ico 0 δ, m ^ 2 < 2 / (γ - 1) →
        ρ m / ρ₀ = Real.rpow (1 - (γ - 1) * m ^ 2 / 2) (1 / (γ - 1))) ∧
      (fun m => ρ m / ρ₀ -
        (1 - m ^ 2 / 2 + (2 - γ) * m ^ 4 / 8)) =O[𝓝[>] 0]
          (fun m : ℝ => m ^ 6) ∧
      (∀ m ∈ Ico 0 δ, ρ m / ρ₀ =
        Real.rpow (1 + (γ - 1) * M m ^ 2 / 2) (-(1 / (γ - 1)))) ∧
      Tendsto M (𝓝[>] 0) (𝓝 0) ∧
      (fun m => ρ m / ρ₀ -
        (1 - M m ^ 2 / 2 + γ * M m ^ 4 / 8)) =O[𝓝[>] 0]
          (fun m => M m ^ 6)) ∧
    (∀ (L : ℝ), 0 < L → ∀ (d : ℝ → E → ℝ) (w : ℝ → E → E) (x : E),
      (∀ᶠ m in 𝓝[>] 0,
        DifferentiableAt ℝ (d m) x ∧ DifferentiableAt ℝ (w m) x ∧
        d m x = ρ m ∧ ‖w m x‖ ≤ U m ∧
        div (fun y => d m y • w m y) x = 0) →
      (fun m => ‖fderiv ℝ (d m) x‖) =O[𝓝[>] 0]
        (fun m => ρ₀ * m ^ 2 / L) →
      (fun m => div (w m) x) =O[𝓝[>] 0] (fun m => m ^ 2 * U m / L) ∧
      Tendsto (fun m => L * div (w m) x / U m) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ (L : ℝ), 0 < L → ∀ (ω : ℝ → ℝ),
      (∀ᶠ m in 𝓝[>] 0, 0 ≤ ω m) →
      Tendsto (fun m => ω m * L / c₀) (𝓝[>] 0) (𝓝 0) →
      ∀ (d : ℝ → ℝ → E → ℝ) (w : ℝ → ℝ → E → E) (t : ℝ) (x : E),
      (∀ᶠ m in 𝓝[>] 0,
        DifferentiableAt ℝ (d m t) x ∧ DifferentiableAt ℝ (w m t) x ∧
        DifferentiableAt ℝ (fun s => d m s x) t ∧
        d m t x = ρ m ∧ ‖w m t x‖ ≤ U m ∧
        deriv (fun s => d m s x) t + div (fun y => d m t y • w m t y) x = 0) →
      (fun m => ‖fderiv ℝ (d m t) x‖) =O[𝓝[>] 0]
        (fun m => ρ₀ * m ^ 2 / L) →
      (fun m => deriv (fun s => d m s x) t) =O[𝓝[>] 0]
        (fun m => ρ₀ * m ^ 2 * ω m) →
      (fun m => div (w m t) x) =O[𝓝[>] 0]
        (fun m => m ^ 2 * (U m / L + ω m)) ∧
      Tendsto (fun m => L * div (w m t) x / U m) (𝓝[>] 0) (𝓝 0))

end WantedExt.Physics
