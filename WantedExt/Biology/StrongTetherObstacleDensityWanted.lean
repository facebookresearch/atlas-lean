/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Quasi-static obstacle density under strong tethers -/

@[expose] public section

namespace WantedExt.Biology.StrongTetherObstacleDensityWanted

open MeasureTheory Filter
open scoped BigOperators Convolution Topology ContDiff
open Laplacian

/-- The Euclidean space of obstacle positions and anchor labels. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The normalized isotropic Gaussian, used only for positive noise. -/
noncomputable def maxwellian (n : ℕ) (δ : ℝ) (z : Space n) : ℝ :=
  ∏ i, ProbabilityTheory.gaussianPDFReal 0 δ.toNNReal (z i)

/-- The SPP density smoothed by the interaction kernel. -/
noncomputable def smoothedDensity {n : ℕ} (φ : Space n → ℝ)
    (ρg : Space n → ℝ → ℝ) (x : Space n) (t : ℝ) : ℝ :=
  (φ ⋆ fun z => ρg z t) x

/-- The velocity `-(1/η) ∇ₓ r(x, t)` induced by the field `r`. -/
noncomputable def obstacleVelocity {n : ℕ} (η : ℝ)
    (r : Space n → ℝ → ℝ) (x : Space n) (t : ℝ) : Space n :=
  (-η⁻¹) • gradient (fun z => r z t) x

/-- The operator `u ↦ ∇ₓ · ((x - y) u + δ ∇ₓ u)` (divergence as derivative trace). -/
noncomputable def tetherOperator {n : ℕ} (δ : ℝ)
    (u : Space n → Space n → ℝ → ℝ) (x y : Space n) (t : ℝ) : ℝ :=
  (fderiv ℝ (fun z => u z y t • (z - y) +
    δ • gradient (fun w => u w y t) z) x).toLinearMap.trace ℝ (Space n)

/-- Time differentiation and transport by the SPP-induced drift. -/
noncomputable def transportOperator {n : ℕ} (η : ℝ) (r : Space n → ℝ → ℝ)
    (u : Space n → Space n → ℝ → ℝ) (x y : Space n) (t : ℝ) : ℝ :=
  deriv (fun s => u x y s) t +
    (fderiv ℝ (fun z => u z y t • obstacleVelocity η r z t) x).toLinearMap.trace
      ℝ (Space n)

/-- `((Δₓ r)² - H(r) : H(r)) / 2`, `H(r)` the Hessian of `r(·, t)`, `A : B = ∑ᵢⱼ Aᵢⱼ Bᵢⱼ`. -/
noncomputable def quadraticCorrection {n : ℕ} (r : Space n → ℝ → ℝ)
    (x : Space n) (t : ℝ) : ℝ :=
  ((Δ (fun z => r z t)) x ^ 2 -
    ∑ i, ∑ j, (bilinearIteratedFDerivTwo ℝ (fun z => r z t) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2) / 2

/-- The map `x ↦ x + (γ/η) ∇ₓ r(x, t)`. -/
noncomputable def displacement {n : ℕ} (η γ : ℝ) (r : Space n → ℝ → ℝ)
    (t : ℝ) (x : Space n) : Space n :=
  x + (γ / η) • gradient (fun z => r z t) x

/-- Integration over uniformly distributed anchors, of density one. -/
noncomputable def obstacleDensity {n : ℕ}
    (f : ℝ → ℝ → Space n → Space n → ℝ → ℝ)
    (γ δ : ℝ) (x : Space n) (t : ℝ) : ℝ :=
  ∫ y, f γ δ x y t

/-- A smooth field with bounded derivatives of every order on space-time. -/
def BoundedSmooth {n : ℕ} (r : Space n → ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun p : Space n × ℝ => r p.1 p.2) ∧
    ∀ k : ℕ, ∃ C : ℝ, ∀ p : Space n × ℝ,
      ‖iteratedFDeriv ℝ k (fun q : Space n × ℝ => r q.1 q.2) p‖ ≤ C

/-- For every `δ > 0`: `F₀, F₁, F₂` jointly smooth, Schwartz in `x` and in `y`, `∫ F₀ dx = 1`,
`∫ F₁ dx = ∫ F₂ dx = 0`, `A_y F₀ = 0`, `A_y F₁ = ∂ₜF₀ + ∇ₓ·(ṽF₀)`, `A_y F₂ = ∂ₜF₁ + ∇ₓ·(ṽF₁)`,
`A_y u = ∇ₓ·((x - y)u + δ∇ₓu)`, `ṽ = -(1/η)∇ₓ r`. -/
def IsCoefficientHierarchy {n : ℕ} (η : ℝ) (r : Space n → ℝ → ℝ)
    (F : ℝ → Fin 3 → Space n → Space n → ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    (∀ j : Fin 3,
      ContDiff ℝ ∞ (fun p : Space n × Space n × ℝ => F δ j p.1 p.2.1 p.2.2)) ∧
    (∀ (j : Fin 3) (y : Space n) (t : ℝ),
      ∃ u : SchwartzMap (Space n) ℝ, ∀ x, u x = F δ j x y t) ∧
    (∀ (j : Fin 3) (x : Space n) (t : ℝ),
      ∃ u : SchwartzMap (Space n) ℝ, ∀ y, u y = F δ j x y t) ∧
    (∀ (j : Fin 3) (y : Space n) (t : ℝ),
      (∫ x, F δ j x y t) = if j = 0 then 1 else 0) ∧
    (∀ (x y : Space n) (t : ℝ),
      tetherOperator δ (F δ 0) x y t = 0 ∧
      tetherOperator δ (F δ 1) x y t = transportOperator η r (F δ 0) x y t ∧
      tetherOperator δ (F δ 2) x y t = transportOperator η r (F δ 1) x y t)

/-- For all `γ, δ > 0`, `f` is smooth, `≥ 0`, integrable in `x` with `∫ f dx = 1`, integrable in
`y`, and `∂ₜf + ∇ₓ·(ṽf) = γ⁻¹∇ₓ·((x - y)f + δ∇ₓf)`, `ṽ = -(1/η)∇ₓ r`. -/
def IsObstacleModel {n : ℕ} (η : ℝ) (r : Space n → ℝ → ℝ)
    (f : ℝ → ℝ → Space n → Space n → ℝ → ℝ) : Prop :=
  ∀ γ δ : ℝ, 0 < γ → 0 < δ →
    ContDiff ℝ ∞ (fun p : Space n × Space n × ℝ => f γ δ p.1 p.2.1 p.2.2) ∧
    (∀ (x y : Space n) (t : ℝ), 0 ≤ f γ δ x y t) ∧
    (∀ (y : Space n) (t : ℝ), Integrable (fun x => f γ δ x y t) ∧
      (∫ x, f γ δ x y t) = 1) ∧
    (∀ (x : Space n) (t : ℝ), Integrable (fun y => f γ δ x y t)) ∧
    (∀ (x y : Space n) (t : ℝ),
      transportOperator η r (f γ δ) x y t = γ⁻¹ * tetherOperator δ (f γ δ) x y t)

/-- The remainder `f - (F₀ + γF₁ + γ²F₂)`. -/
noncomputable def expansionRemainder {n : ℕ}
    (f : ℝ → ℝ → Space n → Space n → ℝ → ℝ)
    (F : ℝ → Fin 3 → Space n → Space n → ℝ → ℝ)
    (γ δ : ℝ) (x y : Space n) (t : ℝ) : ℝ :=
  f γ δ x y t - (F δ 0 x y t + γ * F δ 1 x y t + γ ^ 2 * F δ 2 x y t)

/-- For `δ > 0`, all `x, y, t`: `f - (F₀ + γF₁ + γ²F₂) = O(γ³)` as `γ → 0⁺`; for all `x, t`, some
`C`, `ε > 0`: for `0 < γ, δ < ε` it is integrable in `y` and `|∫ it dy| ≤ Cγ³`. -/
def HasStrongTetherExpansion {n : ℕ}
    (f : ℝ → ℝ → Space n → Space n → ℝ → ℝ)
    (F : ℝ → Fin 3 → Space n → Space n → ℝ → ℝ) : Prop :=
  (∀ (δ : ℝ), 0 < δ → ∀ (x y : Space n) (t : ℝ),
    Asymptotics.IsBigO (𝓝[Set.Ioi 0] 0)
      (fun γ => expansionRemainder f F γ δ x y t) (fun γ : ℝ => γ ^ 3)) ∧
  (∀ (x : Space n) (t : ℝ), ∃ C ε : ℝ, 0 < ε ∧
    ∀ γ δ : ℝ, 0 < γ → γ < ε → 0 < δ → δ < ε →
      Integrable (fun y => expansionRemainder f F γ δ x y t) ∧
      ‖∫ y, expansionRemainder f F γ δ x y t‖ ≤ C * γ ^ 3)

/-- `1 - γ(r - M_{2δ} ⋆ r)/(δη) - γ²∂ₜΔₓr/η + γ²N(r)/η²`, `M_{2δ}` the centred Gaussian of variance
`2δ` (where `N(r) = ((Δₓ r)² - H(r) : H(r)) / 2`, with `H(r)` the Hessian of `r(·, t)` and
`A : B = ∑ᵢⱼ Aᵢⱼ Bᵢⱼ`). -/
noncomputable def noisyApproximation {n : ℕ} (η γ δ : ℝ)
    (r : Space n → ℝ → ℝ) (x : Space n) (t : ℝ) : ℝ :=
  1 - γ / (δ * η) * (r x t - (maxwellian n (2 * δ) ⋆ fun z => r z t) x) -
    γ ^ 2 / η * deriv (fun s => (Δ (fun z => r z s)) x) t +
    γ ^ 2 / η ^ 2 * quadraticCorrection r x t

/-- `1 + γΔₓr/η - γ²∂ₜΔₓr/η + γ²N(r)/η²` (where `N(r) = ((Δₓ r)² - H(r) : H(r)) / 2`, with `H(r)`
the Hessian of `r(·, t)` and `A : B = ∑ᵢⱼ Aᵢⱼ Bᵢⱼ`). -/
noncomputable def noiselessApproximation {n : ℕ} (η γ : ℝ)
    (r : Space n → ℝ → ℝ) (x : Space n) (t : ℝ) : ℝ :=
  1 + γ / η * (Δ (fun z => r z t)) x -
    γ ^ 2 / η * deriv (fun s => (Δ (fun z => r z s)) x) t +
    γ ^ 2 / η ^ 2 * quadraticCorrection r x t

/-- **Quasi-static obstacle density under strong tethers.** With anchor density one,
`r = φ ⋆ ρg`, positive friction `η`, and `γ = η / κ`, the normalized formal hierarchy
has Gaussian leading term and potential-driven first correction. Its macroscopic density
has the noisy expansion with remainders `O(γ² δ) + O(γ³)`. A separately assumed
macroscopic limit as `δ → 0⁺` has the noiseless expansion and displacement-Jacobian refinement.
All remainder estimates are pointwise in position and time. The noisy estimates use the
product of the right-neighborhood filters at zero; the noiseless estimates use the right
neighborhood filter in `γ`. The Gaussian formula is asserted only for `δ > 0`.

This formulation interprets the formal expansion in a class of bounded smooth forcing
fields and Schwartz coefficient slices, with a uniform bound on the integrated remainder.
These are explicit analytic conditions of this formulation, rather than conclusions about
arbitrary solutions or their initial layers.

Clause correspondence with the cited Theorem 2 and Lemma 2:
1. `maxwellian` is `(2πδ)^(-n/2) exp(-‖z‖²/(2δ))`, and `F δ 0 x y t = Mδ(x-y)`.
2. With `V = -r/η`, `F δ 1 x y t = Mδ(x-y) (V(x) - (Mδ ⋆ V)(y)) / δ`.
3. `noisyApproximation` is `1 - γ(r - M(2δ) ⋆ r)/(δη) - γ² ∂t Δr/η + γ² N(r)/η²`;
   the noisy density clause supplies the separate `O(γ²δ)` and `O(γ³)` errors.
4. `quadraticCorrection` defines `N(r) = ((Δr)² - H(r):H(r))/2`.
5. `noiselessApproximation` replaces the first correction by `γ Δr/η`, with error `O(γ³)`.
6. The last clause replaces the spatial terms by `det J_Y`, where
   `Y(x) = x + (γ/η) ∇r(x)`, retaining `-γ² ∂t Δr/η` and error `O(γ³)`.

Source: P. Aceves-Sanchez, P. Degond, E. E. Keaveny, A. Manhart,
S. Merino-Aceituno and D. Peurichard, "Large-scale dynamics of self-propelled particles
moving through obstacles: model derivation and pattern formation", Bulletin of Mathematical
Biology 82 (2020), 129, Theorem 2 and Lemma 2, https://doi.org/10.1007/s11538-020-00805-z. -/
theorem_wanted strong_tether_obstacle_density (n : ℕ) (hn : 0 < n)
    (η : ℝ) (hη : 0 < η) (φ : Space n → ℝ) (ρg : Space n → ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφeven : ∀ x, φ (-x) = φ x)
    (hρg : ∀ x t, 0 ≤ ρg x t)
    (hconv : ∀ t, ConvolutionExists φ (fun z => ρg z t)
      (ContinuousLinearMap.lsmul ℝ ℝ) volume)
    (hr : BoundedSmooth (smoothedDensity φ ρg))
    (f : ℝ → ℝ → Space n → Space n → ℝ → ℝ)
    (F : ℝ → Fin 3 → Space n → Space n → ℝ → ℝ)
    (ρzero : ℝ → Space n → ℝ → ℝ)
    (hmodel : IsObstacleModel η (smoothedDensity φ ρg) f)
    (hcoeff : IsCoefficientHierarchy η (smoothedDensity φ ρg) F)
    (hexpansion : HasStrongTetherExpansion f F)
    (hzero : ∀ (γ : ℝ), 0 < γ → ∀ (x : Space n) (t : ℝ),
      Tendsto (fun δ => obstacleDensity f γ δ x t) (𝓝[Set.Ioi 0] 0)
        (𝓝 (ρzero γ x t))) :
    (∀ (δ : ℝ), 0 < δ → ∀ z : Space n,
      maxwellian n δ z = (2 * Real.pi * δ) ^ (-(n : ℝ) / 2) *
        Real.exp (-‖z‖ ^ 2 / (2 * δ))) ∧
    (∀ (δ : ℝ), 0 < δ → ∀ (x y : Space n) (t : ℝ),
      F δ 0 x y t = maxwellian n δ (x - y)) ∧
    (∀ (δ : ℝ), 0 < δ → ∀ (x y : Space n) (t : ℝ),
      F δ 1 x y t = δ⁻¹ * maxwellian n δ (x - y) *
        ((-smoothedDensity φ ρg x t / η) -
          (maxwellian n δ ⋆ fun z => -smoothedDensity φ ρg z t / η) y)) ∧
    (∀ (x : Space n) (t : ℝ),
      ∃ Eδ Eγ : ℝ × ℝ → ℝ,
        (∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 →
          obstacleDensity f p.1 p.2 x t -
            noisyApproximation η p.1 p.2 (smoothedDensity φ ρg) x t = Eδ p + Eγ p) ∧
        Asymptotics.IsBigO ((𝓝[Set.Ioi 0] 0) ×ˢ (𝓝[Set.Ioi 0] 0))
          Eδ (fun p : ℝ × ℝ => p.1 ^ 2 * p.2) ∧
        Asymptotics.IsBigO ((𝓝[Set.Ioi 0] 0) ×ˢ (𝓝[Set.Ioi 0] 0))
          Eγ (fun p : ℝ × ℝ => p.1 ^ 3)) ∧
    (∀ (x : Space n) (t : ℝ),
      Asymptotics.IsBigO (𝓝[Set.Ioi 0] 0)
        (fun γ => ρzero γ x t -
          noiselessApproximation η γ (smoothedDensity φ ρg) x t)
        (fun γ : ℝ => γ ^ 3)) ∧
    (∀ (x : Space n) (t : ℝ),
      Asymptotics.IsBigO (𝓝[Set.Ioi 0] 0)
        (fun γ => ρzero γ x t -
          ((fderiv ℝ (displacement η γ (smoothedDensity φ ρg) t) x).toLinearMap.det -
            γ ^ 2 / η * deriv (fun s =>
              (Δ (fun z => smoothedDensity φ ρg z s)) x) t))
        (fun γ : ℝ => γ ^ 3))

end WantedExt.Biology.StrongTetherObstacleDensityWanted
