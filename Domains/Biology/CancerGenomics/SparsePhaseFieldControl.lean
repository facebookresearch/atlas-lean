/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sparse optimal control of a viscous Cahn–Hilliard tumour model with logarithmic potential

The setting of Sprekels and Tröltzsch for the sparse optimal control of a phase field model of
tumour growth on a smooth bounded domain `Ω ⊂ ℝ³` over the cylinder `Q = Ω × (0, T)`: the tumour
fraction `φ`, its chemical potential `μ` and the nutrient `σ` solve

* `α ∂ₜμ + ∂ₜφ - Δμ = P(φ) (σ + χ (1 - φ) - μ) - h u₁`,
* `β ∂ₜφ - Δφ + F₁'(φ) + F₂'(φ) = μ + χ σ`,
* `∂ₜσ - Δσ = -χ Δφ - P(φ) (σ + χ (1 - φ) - μ) + u₂`,

with homogeneous Neumann conditions and initial data `(μ₀, φ₀, σ₀)`, for a control `u = (u₁, u₂)`
(here `u 0` and `u 1`) in the box `U_ad` of `(A5)`. The cost is
`J = (b₁/2) ‖φ - φ̂_Q‖²_{L²(Q)} + (b₂/2) ‖φ(T) - φ̂_Ω‖²_{L²(Ω)} + (b₃/2) ‖u‖²_{L²(Q)²} + κ g(u)`
with the sparsity term `g(u) = ∫_Q (|u₁| + |u₂|)`.

Space-time functions are curried, `y : ℝ → E 3 → ℝ` with `y t x` the value at time `t` and place
`x`; integrals over `Q` use `spaceTimeMeasure Ω T`, the product of Lebesgue measure on `(0, T)`
and on `Ω`. Every solution notion names its time derivatives and Laplacians as functions in
`L²(Q)` and requires them; Neumann conditions enter through Green-formula identities against test
functions that need not vanish on `∂Ω`. The singular part `F₁ : ℝ → [0, +∞]` of the potential is
recorded by its restriction to `(-1, 1)` (`IsSingularPotential`), and assumption `(A6)` only
fixes a radius `R` with `U_ad ⊂ {‖u‖_{L^∞} < R}`.

Main results: the derivative and singularity properties of the logarithmic potential
(`isSingularPotential_logPotential`), the subgradient inequality of the sparsity term
(`l1Cost_add_integral_le`) and its one-sided directional derivative (`tendsto_l1Cost_slope`).

## References

* J. Sprekels and F. Tröltzsch, "Second-order sufficient conditions in the sparse optimal control
  of a phase field tumor growth model with logarithmic potential", *ESAIM: Control Optim. Calc.
  Var.* 30 (2024), 13, <https://doi.org/10.1051/cocv/2023084>. Locators follow the preprint
  arXiv:2306.06389v1: problem (CP) (1.1)–(1.7), the logarithmic potential (1.9), the spaces
  (1.10), assumptions (A1)–(A6) and Remark 2.1 of Section 2, Theorem 2.2, the linearized system
  (2.16)–(2.20), the adjoint system (3.1)–(3.13), the derivative formula (3.16), Theorems 3.2,
  3.4 and 3.6, the subdifferential (3.25), the cones (3.30) and (3.32), the directional derivative
  (3.31) and the second-derivative formula (3.40).
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn MemH1On)

@[expose] public section

namespace Domains.Biology.CancerGenomics.SparsePhaseFieldControl

/-! ### Domain, cylinder and test functions -/

/-- **Smooth bounded domain in ℝ³.** `Ω ⊆ ℝ³` is bounded and connected, and has a global `C^∞`
defining function: some `ρ : ℝ³ → ℝ` that is `C^∞` (`ContDiff ℝ ∞`, not the analytic `⊤`), with
`Ω = {x | ρ x < 0}` and nonzero derivative `Dρ(x)` at every zero `x` of `ρ`.
Connectedness (`IsConnected`) includes nonemptiness.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 1 (open bounded domain `Ω ⊂ ℝ³` with smooth boundary `Γ`). -/
def IsSmoothBoundedDomain (Ω : Set (E 3)) : Prop :=
  Bornology.IsBounded Ω ∧ IsConnected Ω ∧
    ∃ ρ : E 3 → ℝ, ContDiff ℝ ∞ ρ ∧ Ω = {x | ρ x < 0} ∧ ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0

/-- **Space-time measure on the cylinder.** For `Ω ⊆ ℝ³` and `T : ℝ`, the measure on `ℝ × ℝ³`
that is the product of Lebesgue measure restricted to `(0, T)` and Lebesgue measure restricted to
`Ω`, so that `∫ z, f z ∂(spaceTimeMeasure Ω T)` is `∬_Q f` over `Q = Ω × (0, T)` (time first).

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 1 (the cylinder `Q = Ω × (0, T)`). -/
noncomputable def spaceTimeMeasure (Ω : Set (E 3)) (T : ℝ) : Measure (ℝ × E 3) :=
  (volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)

/-- **Time derivative of a space-time function.** For `ψ : ℝ × ℝ³ → ℝ`, `timeDeriv ψ (t, x)` is
the Fréchet derivative of `ψ` at `(t, x)` applied to `(1, 0)`, that is `∂ₜψ(t, x)`; it is `0`
where `ψ` is not differentiable.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 1 (the operator `∂ₜ`). -/
noncomputable def timeDeriv (ψ : ℝ × E 3 → ℝ) (z : ℝ × E 3) : ℝ :=
  fderiv ℝ ψ z (1, 0)

/-- **Spatial partial derivative of a space-time function.** For `ψ : ℝ × ℝ³ → ℝ` and a
coordinate `i`, `spaceDeriv i ψ (t, x)` is the Fréchet derivative of `ψ` at `(t, x)` applied to
`(0, eᵢ)`, that is `∂ₓᵢψ(t, x)`; it is `0` where `ψ` is not differentiable.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 3, weak adjoint system (3.10) (the gradient `∇v`). -/
noncomputable def spaceDeriv (i : Fin 3) (ψ : ℝ × E 3 → ℝ) (z : ℝ × E 3) : ℝ :=
  fderiv ℝ ψ z (0, EuclideanSpace.single i 1)

/-- **Test function on the open cylinder.** `ψ : ℝ × ℝ³ → ℝ` is `C^∞` (`ContDiff ℝ ∞`), has
compact support, and its support lies in `(0, T) × Ω`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 1 (the cylinder `Q`). -/
def IsSpaceTimeTestFunction (Ω : Set (E 3)) (T : ℝ) (ψ : ℝ × E 3 → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo 0 T ×ˢ Ω

/-! ### Parabolic function classes -/

/-- **Weak time derivative in `L²(Q)`.** For `y, yt : ℝ → ℝ³ → ℝ`, `IsWeakTimeDeriv Ω T y yt`
holds when `y` and `yt` (as functions of `(t, x)`) lie in `L²(Q)` for `spaceTimeMeasure Ω T` and
`∬_Q y ∂ₜψ = -∬_Q yt ψ` for every test function `ψ` on `(0, T) × Ω`
(`IsSpaceTimeTestFunction`).

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 2, regularity (2.4)–(2.6) (the factor `H¹(0, T; H)`). -/
def IsWeakTimeDeriv (Ω : Set (E 3)) (T : ℝ) (y yt : ℝ → E 3 → ℝ) : Prop :=
  MemLp (Function.uncurry y) 2 (spaceTimeMeasure Ω T) ∧
    MemLp (Function.uncurry yt) 2 (spaceTimeMeasure Ω T) ∧
    ∀ ψ, IsSpaceTimeTestFunction Ω T ψ →
      ∫ z, y z.1 z.2 * timeDeriv ψ z ∂(spaceTimeMeasure Ω T) =
        -∫ z, yt z.1 z.2 * ψ z ∂(spaceTimeMeasure Ω T)

/-- **Neumann Laplacian on `Ω`.** For `v, w : ℝ³ → ℝ`, `IsNeumannLaplacian Ω v w` holds when
`v, w ∈ L²(Ω)`, `v` has weak partial derivatives `Dᵢv ∈ L²(Ω)` on `Ω`
(`IsWeakPartialDerivOn`), and `∫_Ω ∑ᵢ Dᵢv ∂ᵢψ = -∫_Ω w ψ` for every `C^∞` compactly supported
`ψ : ℝ³ → ℝ`. Here `w` plays `Δv`; the test functions need not vanish on `∂Ω`, as the source's
tests `v ∈ V = H¹(Ω)` need not, which imposes the homogeneous Neumann condition `∂ₙv = 0`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 1, (1.10) (the space `W₀ = {v ∈ H²(Ω) : ∂ₙv = 0 on Γ}`), and
Section 3, (3.10)–(3.12) (test functions `v ∈ V`). -/
def IsNeumannLaplacian (Ω : Set (E 3)) (v w : E 3 → ℝ) : Prop :=
  MemLp v 2 (volume.restrict Ω) ∧ MemLp w 2 (volume.restrict Ω) ∧
    ∃ Dv : Fin 3 → E 3 → ℝ,
      (∀ i, MemLp (Dv i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i v (Dv i)) ∧
      ∀ ψ : E 3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ x in Ω, ∑ i, Dv i x * partialDeriv i ψ x = -∫ x in Ω, w x * ψ x

/-- **Continuity in time with values in `L²(Ω)`.** For `y : ℝ → ℝ³ → ℝ`,
`IsL2ContinuousOn Ω T y` holds when `y t ∈ L²(Ω)` for every `t ∈ [0, T]` and
`‖y t - y t₀‖_{L²(Ω)} → 0` as `t → t₀` within `[0, T]`, for every `t₀ ∈ [0, T]`. Initial and
terminal values `y 0` and `y T` are read from this representative.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 2, regularity (2.4)–(2.6) (the factor `C⁰([0, T]; V)`, here with
values in `L²(Ω)`). -/
def IsL2ContinuousOn (Ω : Set (E 3)) (T : ℝ) (y : ℝ → E 3 → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, MemLp (y t) 2 (volume.restrict Ω)) ∧
    ∀ t₀ ∈ Icc 0 T,
      Tendsto (fun t => eLpNorm (y t - y t₀) 2 (volume.restrict Ω)) (𝓝[Icc 0 T] t₀) (𝓝 0)

/-- **Continuity in time with values in `H¹(Ω)`.** For `y : ℝ → ℝ³ → ℝ`,
`IsH1ContinuousOn Ω T y` holds when `y` is continuous from `[0, T]` into `L²(Ω)`
(`IsL2ContinuousOn`) and there is `Dy : Fin 3 → ℝ → ℝ³ → ℝ` such that, for each coordinate `i`,
`Dy i t` is a weak partial derivative `∂ᵢ(y t)` on `Ω` (`IsWeakPartialDerivOn`) for every
`t ∈ [0, T]` and `Dy i` is continuous from `[0, T]` into `L²(Ω)`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 2, regularity (2.4)–(2.6) (the factor `C⁰([0, T]; V)`, with
`V = H¹(Ω)` from (1.10)). -/
def IsH1ContinuousOn (Ω : Set (E 3)) (T : ℝ) (y : ℝ → E 3 → ℝ) : Prop :=
  IsL2ContinuousOn Ω T y ∧ ∃ Dy : Fin 3 → ℝ → E 3 → ℝ, ∀ i,
    (∀ t ∈ Icc 0 T, IsWeakPartialDerivOn Ω i (y t) (Dy i t)) ∧ IsL2ContinuousOn Ω T (Dy i)

/-- **Parabolic trajectory with Neumann Laplacian.** For `y, yt, ly : ℝ → ℝ³ → ℝ`,
`IsParabolicTrajectory Ω T y yt ly` holds when `yt` is the weak time derivative of `y` in
`L²(Q)` (`IsWeakTimeDeriv`), `ly ∈ L²(Q)`, for almost every `t ∈ (0, T)` the slice `ly t` is the
Neumann Laplacian of `y t` (`IsNeumannLaplacian`), and `y` is continuous from `[0, T]` into
`H¹(Ω)` (`IsH1ContinuousOn`). Here `yt` plays `∂ₜy` and `ly` plays `Δy`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 2, regularity (2.4)–(2.6) and the space
`Z = H¹(0, T; H) ∩ C⁰([0, T]; V) ∩ L²(0, T; W₀)` of (2.14). -/
structure IsParabolicTrajectory (Ω : Set (E 3)) (T : ℝ) (y yt ly : ℝ → E 3 → ℝ) : Prop where
  /-- `yt` is the weak time derivative of `y`, both in `L²(Q)`. -/
  weakTimeDeriv : IsWeakTimeDeriv Ω T y yt
  /-- The Laplacian `ly` lies in `L²(Q)`. -/
  laplacian_memLp : MemLp (Function.uncurry ly) 2 (spaceTimeMeasure Ω T)
  /-- For almost every time, `ly t` is the Neumann Laplacian of `y t`. -/
  neumann : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), IsNeumannLaplacian Ω (y t) (ly t)
  /-- `y` is continuous from `[0, T]` into `H¹(Ω)`. -/
  h1Continuous : IsH1ContinuousOn Ω T y

/-- **Phase-field trajectory.** For `y, yt, ly : ℝ → ℝ³ → ℝ`, `IsPhaseTrajectory Ω T y yt ly`
holds when `(y, yt, ly)` is a parabolic trajectory (`IsParabolicTrajectory`), there is `C` with
`‖yt t‖_{L²(Ω)} ≤ C` and `‖ly t‖_{L²(Ω)} ≤ C` for almost every `t ∈ (0, T)`, `yt` has weak
spatial partial derivatives `Dyt i ∈ L²(Q)` (`IsWeakPartialDerivOn` for almost every time), and
`y` is continuous on `[0, T] × Ω̄`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 2, regularity (2.5) and the space
`X̃ = W^{1,∞}(0, T; H) ∩ H¹(0, T; V) ∩ L^∞(0, T; W₀) ∩ C⁰(Q̄)` of (2.11). -/
structure IsPhaseTrajectory (Ω : Set (E 3)) (T : ℝ) (y yt ly : ℝ → E 3 → ℝ) : Prop where
  /-- `(y, yt, ly)` is a parabolic trajectory. -/
  parabolic : IsParabolicTrajectory Ω T y yt ly
  /-- The slices of `yt` and `ly` are bounded in `L²(Ω)` for almost every time. -/
  bounded : ∃ C : ℝ, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
    eLpNorm (yt t) 2 (volume.restrict Ω) ≤ ENNReal.ofReal C ∧
      eLpNorm (ly t) 2 (volume.restrict Ω) ≤ ENNReal.ofReal C
  /-- `yt` has weak spatial partial derivatives in `L²(Q)`. -/
  timeDeriv_gradient : ∃ Dyt : Fin 3 → ℝ → E 3 → ℝ, ∀ i,
    MemLp (Function.uncurry (Dyt i)) 2 (spaceTimeMeasure Ω T) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), IsWeakPartialDerivOn Ω i (yt t) (Dyt i t)
  /-- `y` is continuous on `[0, T] × Ω̄`. -/
  continuousOn : ContinuousOn (Function.uncurry y) (Icc 0 T ×ˢ closure Ω)

/-! ### Data of the state system -/

/-- **Logarithmic potential.** `logPotential r = (1 + r) log (1 + r) + (1 - r) log (1 - r)` for
every real `r`, with Lean's real logarithm (`log 0 = 0` and `log x = log |x|`). The source's
`F_{1,log}` is this formula on `(-1, 1)`, `2 log 2` at `r = ±1`, and `+∞` outside `[-1, 1]`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 1, (1.9) (the potential `F_{1,log}`). -/
noncomputable def logPotential (r : ℝ) : ℝ :=
  (1 + r) * Real.log (1 + r) + (1 - r) * Real.log (1 - r)

/-- **Singular part of the double-well potential.** `F₁ : ℝ → ℝ` satisfies the conditions of
`(A2)` on `(-1, 1)`: it is convex, nonnegative and `C⁵` there, `F₁ 0 = 0`, and
`F₁'(r) → -∞` as `r → -1⁺` and `F₁'(r) → +∞` as `r → 1⁻`, where `F₁' = deriv F₁`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 2, assumption (A2) and (2.1). -/
structure IsSingularPotential (F₁ : ℝ → ℝ) : Prop where
  /-- `F₁` is convex on `(-1, 1)`. -/
  convexOn : ConvexOn ℝ (Ioo (-1) 1) F₁
  /-- `F₁` is nonnegative on `(-1, 1)`. -/
  nonneg : ∀ r ∈ Ioo (-1 : ℝ) 1, 0 ≤ F₁ r
  /-- `F₁ 0 = 0`. -/
  map_zero : F₁ 0 = 0
  /-- `F₁` is `C⁵` on `(-1, 1)`. -/
  contDiffOn : ContDiffOn ℝ 5 F₁ (Ioo (-1) 1)
  /-- `F₁'(r) → -∞` as `r → -1⁺`. -/
  tendsto_deriv_left : Tendsto (deriv F₁) (𝓝[>] (-1)) atBot
  /-- `F₁'(r) → +∞` as `r → 1⁻`. -/
  tendsto_deriv_right : Tendsto (deriv F₁) (𝓝[<] 1) atTop

/-- **Data of the tumour growth system.** The domain `Ω ⊆ ℝ³`, the final time `T`, the constants
`α`, `β`, `χ`, the potentials `F₁`, `F₂`, the proliferation function `P`, the coefficient
`h : ℝ → ℝ³ → ℝ` of the cytotoxic control, the initial data `μ₀`, `φ₀`, `σ₀ : ℝ³ → ℝ`, and the
control bounds `uLow i ≤ u i ≤ uHigh i` for `i = 0, 1`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 1, state system (1.2)–(1.6), and Section 2, (A1)–(A5). -/
structure SystemData where
  /-- The spatial domain `Ω`. -/
  Ω : Set (E 3)
  /-- The final time `T`. -/
  T : ℝ
  /-- The parabolic regularization coefficient `α`. -/
  α : ℝ
  /-- The viscosity coefficient `β`. -/
  β : ℝ
  /-- The chemotactic sensitivity `χ`. -/
  χ : ℝ
  /-- The singular part `F₁` of the potential. -/
  F₁ : ℝ → ℝ
  /-- The smooth part `F₂` of the potential. -/
  F₂ : ℝ → ℝ
  /-- The proliferation function `P`. -/
  P : ℝ → ℝ
  /-- The coefficient `h(x, t)` of the cytotoxic control `u₁`, written `h t x`. -/
  h : ℝ → E 3 → ℝ
  /-- The initial chemical potential `μ₀`. -/
  μ₀ : E 3 → ℝ
  /-- The initial tumour fraction `φ₀`. -/
  φ₀ : E 3 → ℝ
  /-- The initial nutrient concentration `σ₀`. -/
  σ₀ : E 3 → ℝ
  /-- The lower control bounds `u̲ᵢ`. -/
  uLow : Fin 2 → ℝ
  /-- The upper control bounds `ūᵢ`. -/
  uHigh : Fin 2 → ℝ

/-- **Assumptions (A1)–(A5) on the system data.** `Ω` is a smooth bounded domain, `T > 0`,
`α, β, χ > 0` (A1); `F₁` satisfies `IsSingularPotential`, and `F₂` is `C⁵` with Lipschitz
derivative (A2); `P` is `C³`, nonnegative, with `P, P', P'', P'''` bounded on `ℝ`, and `h` is
essentially bounded and nonnegative almost everywhere on `Q` (A3); `μ₀, σ₀ ∈ H¹(Ω) ∩ L^∞(Ω)`
(`MemH1On`), `φ₀` has a Neumann Laplacian in `L²(Ω)` (`IsNeumannLaplacian`), and
`a ≤ φ₀ ≤ b` almost everywhere on `Ω` for some `-1 < a ≤ b < 1` (A4); and `uLow i < uHigh i`
(A5).

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 2, assumptions (A1)–(A5), (2.2) and (2.3). -/
structure SystemData.Assumptions (S : SystemData) : Prop where
  /-- `Ω` is a smooth bounded domain. -/
  domain : IsSmoothBoundedDomain S.Ω
  /-- `T > 0`. -/
  T_pos : 0 < S.T
  /-- `α > 0`. -/
  α_pos : 0 < S.α
  /-- `β > 0`. -/
  β_pos : 0 < S.β
  /-- `χ > 0`. -/
  χ_pos : 0 < S.χ
  /-- `F₁` is a singular potential on `(-1, 1)`. -/
  F₁_singular : IsSingularPotential S.F₁
  /-- `F₂` is `C⁵`. -/
  F₂_contDiff : ContDiff ℝ 5 S.F₂
  /-- `F₂'` is Lipschitz. -/
  F₂_lipschitz : ∃ L, LipschitzWith L (deriv S.F₂)
  /-- `P` is `C³`. -/
  P_contDiff : ContDiff ℝ 3 S.P
  /-- `P` is nonnegative. -/
  P_nonneg : ∀ r, 0 ≤ S.P r
  /-- `P` and its first three derivatives are bounded. -/
  P_bounded : ∀ k ≤ 3, ∃ C, ∀ r, |iteratedDeriv k S.P r| ≤ C
  /-- `h ∈ L^∞(Q)`. -/
  h_memLp : MemLp (Function.uncurry S.h) ⊤ (spaceTimeMeasure S.Ω S.T)
  /-- `h ≥ 0` almost everywhere on `Q`. -/
  h_nonneg : ∀ᵐ z ∂(spaceTimeMeasure S.Ω S.T), 0 ≤ S.h z.1 z.2
  /-- `μ₀ ∈ H¹(Ω) ∩ L^∞(Ω)`. -/
  μ₀_mem : MemH1On S.Ω S.μ₀ ∧ MemLp S.μ₀ ⊤ (volume.restrict S.Ω)
  /-- `σ₀ ∈ H¹(Ω) ∩ L^∞(Ω)`. -/
  σ₀_mem : MemH1On S.Ω S.σ₀ ∧ MemLp S.σ₀ ⊤ (volume.restrict S.Ω)
  /-- `φ₀` has a Neumann Laplacian in `L²(Ω)`. -/
  φ₀_neumann : ∃ w, IsNeumannLaplacian S.Ω S.φ₀ w
  /-- `φ₀` is separated from `±1`. -/
  φ₀_separated : ∃ a b : ℝ, -1 < a ∧ b < 1 ∧ ∀ᵐ x ∂(volume.restrict S.Ω), S.φ₀ x ∈ Icc a b
  /-- The control bounds satisfy `uLow i < uHigh i`. -/
  bounds : ∀ i, S.uLow i < S.uHigh i

/-! ### Controls and the state system -/

/-- **Control pair of the tumour model.** A control `u = (u₁, u₂)` is a pair of space-time
functions, `u 0` the cytotoxic drug `u₁` and `u 1` the nutrient supply `u₂`, each written `u i t x`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 1, (1.7)–(1.8). -/
abbrev Control := Fin 2 → ℝ → E 3 → ℝ

/-- **Admissible tumour control.** `u` is admissible for `S` when, for `i = 0, 1`, `u i` is almost
everywhere strongly measurable on `Q` and `uLow i ≤ u i ≤ uHigh i` almost everywhere on `Q`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 2, (2.3) (the set `U_ad`). -/
def IsAdmissible (S : SystemData) (u : Control) : Prop :=
  ∀ i, AEStronglyMeasurable (Function.uncurry (u i)) (spaceTimeMeasure S.Ω S.T) ∧
    ∀ᵐ z ∂(spaceTimeMeasure S.Ω S.T), u i z.1 z.2 ∈ Icc (S.uLow i) (S.uHigh i)

/-- **Strong solution of the state system.** `(μ, φ, σ)` is a strong solution for the control `u`
when there are `μt, φt, σt` and `lμ, lφ, lσ` such that `(μ, μt, lμ)` and `(σ, σt, lσ)` are
parabolic trajectories (`IsParabolicTrajectory`), `(φ, φt, lφ)` is a phase-field trajectory
(`IsPhaseTrajectory`), `μ, σ ∈ L^∞(Q)`, `φ` takes values in `(-1, 1)` on `[0, T] × Ω̄`,
`μ 0 = μ₀`, `φ 0 = φ₀` and `σ 0 = σ₀` almost everywhere on `Ω`, and, almost everywhere on `Q`,

* `α μt + φt - lμ = P(φ) (σ + χ (1 - φ) - μ) - h u₁`,
* `β φt - lφ + F₁'(φ) + F₂'(φ) = μ + χ σ`,
* `σt - lσ = -χ lφ - P(φ) (σ + χ (1 - φ) - μ) + u₂`,

with `F₁' = deriv F₁`, `F₂' = deriv F₂`, `u₁ = u 0` and `u₂ = u 1`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 1, (1.2)–(1.6), and Section 2, Theorem 2.2, (2.4)–(2.6). -/
def IsStrongSolution (S : SystemData) (u : Control) (μ φ σ : ℝ → E 3 → ℝ) : Prop :=
  ∃ μt φt σt lμ lφ lσ : ℝ → E 3 → ℝ,
    IsParabolicTrajectory S.Ω S.T μ μt lμ ∧ IsPhaseTrajectory S.Ω S.T φ φt lφ ∧
    IsParabolicTrajectory S.Ω S.T σ σt lσ ∧
    MemLp (Function.uncurry μ) ⊤ (spaceTimeMeasure S.Ω S.T) ∧
    MemLp (Function.uncurry σ) ⊤ (spaceTimeMeasure S.Ω S.T) ∧
    (∀ t ∈ Icc 0 S.T, ∀ x ∈ closure S.Ω, φ t x ∈ Ioo (-1) 1) ∧
    μ 0 =ᵐ[volume.restrict S.Ω] S.μ₀ ∧ φ 0 =ᵐ[volume.restrict S.Ω] S.φ₀ ∧
    σ 0 =ᵐ[volume.restrict S.Ω] S.σ₀ ∧
    ∀ᵐ z ∂(spaceTimeMeasure S.Ω S.T),
      S.α * μt z.1 z.2 + φt z.1 z.2 - lμ z.1 z.2 =
          S.P (φ z.1 z.2) * (σ z.1 z.2 + S.χ * (1 - φ z.1 z.2) - μ z.1 z.2) -
            S.h z.1 z.2 * u 0 z.1 z.2 ∧
        S.β * φt z.1 z.2 - lφ z.1 z.2 + deriv S.F₁ (φ z.1 z.2) + deriv S.F₂ (φ z.1 z.2) =
          μ z.1 z.2 + S.χ * σ z.1 z.2 ∧
        σt z.1 z.2 - lσ z.1 z.2 =
          -S.χ * lφ z.1 z.2 -
              S.P (φ z.1 z.2) * (σ z.1 z.2 + S.χ * (1 - φ z.1 z.2) - μ z.1 z.2) +
            u 1 z.1 z.2

/-- **Linearized state system.** For a state `(μ, φ, σ)` and a direction `v` (`v 0 = h₁`,
`v 1 = h₂`), `(η, ξ, θ)` solves the linearized system when there are `ηt, ξt, θt` and
`lη, lξ, lθ` such that `(η, ηt, lη)` and `(θ, θt, lθ)` are parabolic trajectories and
`(ξ, ξt, lξ)` is a phase-field trajectory (`IsPhaseTrajectory`),
`η 0 = ξ 0 = θ 0 = 0` almost everywhere on `Ω`, and, almost everywhere on `Q`, with
`G = σ + χ (1 - φ) - μ`,

* `α ηt + ξt - lη = P(φ) (θ - χ ξ - η) + P'(φ) G ξ - h h₁`,
* `β ξt - lξ - η = χ θ - F''(φ) ξ`,
* `θt - lθ + χ lξ = -P(φ) (θ - χ ξ - η) - P'(φ) G ξ + h₂`,

where `P' = deriv P` and `F'' = deriv (deriv (F₁ + F₂))`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 2, system (2.16)–(2.20) with `λ₁ = λ₂ = 1`, `λ₃ = λ₄ = 0`, and
Lemma 2.4 (solutions in `Z × X̃ × Z`). -/
def IsLinearizedSolution (S : SystemData) (μ φ σ : ℝ → E 3 → ℝ) (v : Control)
    (η ξ θ : ℝ → E 3 → ℝ) : Prop :=
  ∃ ηt ξt θt lη lξ lθ : ℝ → E 3 → ℝ,
    IsParabolicTrajectory S.Ω S.T η ηt lη ∧ IsPhaseTrajectory S.Ω S.T ξ ξt lξ ∧
    IsParabolicTrajectory S.Ω S.T θ θt lθ ∧
    η 0 =ᵐ[volume.restrict S.Ω] 0 ∧ ξ 0 =ᵐ[volume.restrict S.Ω] 0 ∧
    θ 0 =ᵐ[volume.restrict S.Ω] 0 ∧
    ∀ᵐ z ∂(spaceTimeMeasure S.Ω S.T),
      S.α * ηt z.1 z.2 + ξt z.1 z.2 - lη z.1 z.2 =
          S.P (φ z.1 z.2) * (θ z.1 z.2 - S.χ * ξ z.1 z.2 - η z.1 z.2) +
              deriv S.P (φ z.1 z.2) *
                (σ z.1 z.2 + S.χ * (1 - φ z.1 z.2) - μ z.1 z.2) * ξ z.1 z.2 -
            S.h z.1 z.2 * v 0 z.1 z.2 ∧
        S.β * ξt z.1 z.2 - lξ z.1 z.2 - η z.1 z.2 =
          S.χ * θ z.1 z.2 - deriv (deriv (S.F₁ + S.F₂)) (φ z.1 z.2) * ξ z.1 z.2 ∧
        θt z.1 z.2 - lθ z.1 z.2 + S.χ * lξ z.1 z.2 =
          -S.P (φ z.1 z.2) * (θ z.1 z.2 - S.χ * ξ z.1 z.2 - η z.1 z.2) -
              deriv S.P (φ z.1 z.2) *
                (σ z.1 z.2 + S.χ * (1 - φ z.1 z.2) - μ z.1 z.2) * ξ z.1 z.2 +
            v 1 z.1 z.2

/-! ### Cost functional -/

/-- **Cost data of the sparse tumour control problem.** The weights `b₁`, `b₂`, `b₃`, the sparsity
parameter `κ`, and the targets `φ̂_Q : ℝ → ℝ³ → ℝ` (written `φQ t x`) and `φ̂_Ω : ℝ³ → ℝ`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 1, cost (1.1). -/
structure CostData where
  /-- The weight `b₁` of the space-time tracking term. -/
  b₁ : ℝ
  /-- The weight `b₂` of the final-time tracking term. -/
  b₂ : ℝ
  /-- The weight `b₃` of the control cost. -/
  b₃ : ℝ
  /-- The sparsity parameter `κ`. -/
  κ : ℝ
  /-- The space-time target `φ̂_Q`. -/
  φQ : ℝ → E 3 → ℝ
  /-- The final-time target `φ̂_Ω`. -/
  φΩ : E 3 → ℝ

/-- **Assumptions (C1)–(C2) on the cost data.** `b₁, b₂ ≥ 0` and `b₃, κ > 0` (C1);
`φ̂_Ω ∈ H¹(Ω)` (`MemH1On`) and `φ̂_Q ∈ L²(Q)` (C2).

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 3, assumptions (C1)–(C2). -/
structure CostData.Assumptions (S : SystemData) (c : CostData) : Prop where
  /-- `b₁ ≥ 0`. -/
  b₁_nonneg : 0 ≤ c.b₁
  /-- `b₂ ≥ 0`. -/
  b₂_nonneg : 0 ≤ c.b₂
  /-- `b₃ > 0`. -/
  b₃_pos : 0 < c.b₃
  /-- `κ > 0`. -/
  κ_pos : 0 < c.κ
  /-- `φ̂_Q ∈ L²(Q)`. -/
  φQ_memLp : MemLp (Function.uncurry c.φQ) 2 (spaceTimeMeasure S.Ω S.T)
  /-- `φ̂_Ω ∈ H¹(Ω)`. -/
  φΩ_memH1 : MemH1On S.Ω c.φΩ

/-- **Sparsity term of the cost.** `l1Cost S u = ∫_Q (|u₁| + |u₂|)`, the integral over `Q` of
`∑ᵢ |u i|`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 1, (1.1), and Section 3.2, (3.24) (the functional `g`). -/
noncomputable def l1Cost (S : SystemData) (u : Control) : ℝ :=
  ∫ z, ∑ i, |u i z.1 z.2| ∂(spaceTimeMeasure S.Ω S.T)

/-- **Smooth part of the cost.** For a control `u` and a tumour fraction `φ`,
`smoothCost S c u φ = (b₁/2) ∬_Q (φ - φ̂_Q)² + (b₂/2) ∫_Ω (φ(T) - φ̂_Ω)² + (b₃/2) ∬_Q ∑ᵢ (u i)²`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 1, (1.1) (the functional `J₁`). -/
noncomputable def smoothCost (S : SystemData) (c : CostData) (u : Control)
    (φ : ℝ → E 3 → ℝ) : ℝ :=
  c.b₁ / 2 * (∫ z, (φ z.1 z.2 - c.φQ z.1 z.2) ^ 2 ∂(spaceTimeMeasure S.Ω S.T)) +
    c.b₂ / 2 * (∫ x in S.Ω, (φ S.T x - c.φΩ x) ^ 2) +
    c.b₃ / 2 * (∫ z, ∑ i, u i z.1 z.2 ^ 2 ∂(spaceTimeMeasure S.Ω S.T))

/-- **Cost functional of the sparse tumour control problem.**
`cost S c u φ = smoothCost S c u φ + κ l1Cost S u`, the value `J((μ, φ, σ), u)`, which depends on
the state only through `φ`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 1, (1.1). -/
noncomputable def cost (S : SystemData) (c : CostData) (u : Control) (φ : ℝ → E 3 → ℝ) : ℝ :=
  smoothCost S c u φ + c.κ * l1Cost S u

/-- **Squared `L²(Q)²` norm of a control.** `controlNormSq S w = ∬_Q ∑ᵢ (w i)²`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 3.3, Theorem 3.6 (the norm `‖·‖_{L²(Q)²}`). -/
noncomputable def controlNormSq (S : SystemData) (w : Control) : ℝ :=
  ∫ z, ∑ i, w i z.1 z.2 ^ 2 ∂(spaceTimeMeasure S.Ω S.T)

/-- **Locally optimal control in `L^∞`.** `u` with tumour fraction `φ` is locally optimal when
there is `ε > 0` such that `cost S c u φ ≤ cost S c w φ'` for every admissible `w` with
`|w i - u i| ≤ ε` almost everywhere on `Q` for `i = 0, 1`, and every strong solution
`(μ', φ', σ')` for `w`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 3.1, (3.17). -/
def IsLocalMinimizer (S : SystemData) (c : CostData) (u : Control) (φ : ℝ → E 3 → ℝ) : Prop :=
  ∃ ε > 0, ∀ w, IsAdmissible S w →
    (∀ i, ∀ᵐ z ∂(spaceTimeMeasure S.Ω S.T), |w i z.1 z.2 - u i z.1 z.2| ≤ ε) →
      ∀ μ' φ' σ', IsStrongSolution S w μ' φ' σ' → cost S c u φ ≤ cost S c w φ'

/-! ### Adjoint system and first-order conditions -/

/-- **Weak solution of the adjoint system.** For a state `(μ, φ, σ)`, `(p, q, r)` is a weak
adjoint solution when there are `pt, lp, rt, lr` and `Dq` such that `(p, pt, lp)` and
`(r, rt, lr)` are parabolic trajectories, `p, r ∈ L^∞(Q)`, `q ∈ L²(Q)` with weak spatial
gradient `Dq ∈ L²(Q)³` (`IsWeakPartialDerivOn` for almost every time) and
`‖q(t)‖_{L²(Ω)} ≤ C` for almost every `t`, `p T = r T = 0` almost everywhere on `Ω`, almost
everywhere on `Q`

* `-α pt - lp - q + P(φ) (p - r) = 0`,
* `-rt - lr - χ q - P(φ) (p - r) = 0`,

and, for every `C^∞` compactly supported `ψ : ℝ × ℝ³ → ℝ` with support in `(0, ∞) × ℝ³`,
`∬_Q [(p + β q) ∂ₜψ + Dq · ∇ₓψ + (χ lr + F''(φ) q - P'(φ) G (p - r) + χ P(φ) (p - r)
- b₁ (φ - φ̂_Q)) ψ] = ∫_Ω b₂ (φ(T) - φ̂_Ω) ψ(T, ·)`, where `G = σ + χ (1 - φ) - μ`,
`P' = deriv P` and `F'' = deriv (deriv (F₁ + F₂))`. The last identity encodes the first adjoint
equation (3.1), its Neumann condition and the terminal condition
`(p + β q)(T) = b₂ (φ(T) - φ̂_Ω)` after integration by parts in time and space.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 3, adjoint system (3.1)–(3.5), regularity (3.6)–(3.9) and weak form
(3.10)–(3.13). -/
def IsAdjointSolution (S : SystemData) (c : CostData) (μ φ σ p q r : ℝ → E 3 → ℝ) : Prop :=
  ∃ (pt lp rt lr : ℝ → E 3 → ℝ) (Dq : Fin 3 → ℝ → E 3 → ℝ),
    IsParabolicTrajectory S.Ω S.T p pt lp ∧ IsParabolicTrajectory S.Ω S.T r rt lr ∧
    MemLp (Function.uncurry p) ⊤ (spaceTimeMeasure S.Ω S.T) ∧
    MemLp (Function.uncurry r) ⊤ (spaceTimeMeasure S.Ω S.T) ∧
    MemLp (Function.uncurry q) 2 (spaceTimeMeasure S.Ω S.T) ∧
    (∀ i, MemLp (Function.uncurry (Dq i)) 2 (spaceTimeMeasure S.Ω S.T)) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo 0 S.T)), ∀ i, IsWeakPartialDerivOn S.Ω i (q t) (Dq i t)) ∧
    (∃ C : ℝ, ∀ᵐ t ∂(volume.restrict (Ioo 0 S.T)),
      eLpNorm (q t) 2 (volume.restrict S.Ω) ≤ ENNReal.ofReal C) ∧
    p S.T =ᵐ[volume.restrict S.Ω] 0 ∧ r S.T =ᵐ[volume.restrict S.Ω] 0 ∧
    (∀ᵐ z ∂(spaceTimeMeasure S.Ω S.T),
      -S.α * pt z.1 z.2 - lp z.1 z.2 - q z.1 z.2 +
          S.P (φ z.1 z.2) * (p z.1 z.2 - r z.1 z.2) = 0 ∧
        -rt z.1 z.2 - lr z.1 z.2 - S.χ * q z.1 z.2 -
          S.P (φ z.1 z.2) * (p z.1 z.2 - r z.1 z.2) = 0) ∧
    ∀ ψ : ℝ × E 3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi 0 ×ˢ univ →
      ∫ z, ((p z.1 z.2 + S.β * q z.1 z.2) * timeDeriv ψ z +
          ∑ i, Dq i z.1 z.2 * spaceDeriv i ψ z +
          (S.χ * lr z.1 z.2 + deriv (deriv (S.F₁ + S.F₂)) (φ z.1 z.2) * q z.1 z.2 -
              deriv S.P (φ z.1 z.2) * (σ z.1 z.2 + S.χ * (1 - φ z.1 z.2) - μ z.1 z.2) *
                (p z.1 z.2 - r z.1 z.2) +
              S.χ * S.P (φ z.1 z.2) * (p z.1 z.2 - r z.1 z.2) -
              c.b₁ * (φ z.1 z.2 - c.φQ z.1 z.2)) * ψ z) ∂(spaceTimeMeasure S.Ω S.T) =
        ∫ x in S.Ω, c.b₂ * (φ S.T x - c.φΩ x) * ψ (S.T, x)

/-- **Subgradient of the sparsity term.** `lam` is a subgradient of `g` at `u` in the pointwise
sense: for `i = 0, 1`, `lam i ∈ L²(Q)` and, almost everywhere on `Q`, `lam i = 1` where
`u i > 0`, `lam i = -1` where `u i < 0`, and `lam i ∈ [-1, 1]` where `u i = 0`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 3.2, (3.25). -/
def IsL1Subgradient (S : SystemData) (u lam : Control) : Prop :=
  ∀ i, MemLp (Function.uncurry (lam i)) 2 (spaceTimeMeasure S.Ω S.T) ∧
    ∀ᵐ z ∂(spaceTimeMeasure S.Ω S.T),
      (0 < u i z.1 z.2 → lam i z.1 z.2 = 1) ∧ (u i z.1 z.2 < 0 → lam i z.1 z.2 = -1) ∧
        (u i z.1 z.2 = 0 → lam i z.1 z.2 ∈ Icc (-1) 1)

/-- **First-order optimality system.** For a control `u`, adjoint components `p, r` and
`lam`, `lam` is a subgradient of `g` at `u` (`IsL1Subgradient`) and, for every admissible `w`,
`∬_Q [(-h p + κ lam₁ + b₃ u₁) (w₁ - u₁) + (r + κ lam₂ + b₃ u₂) (w₂ - u₂)] ≥ 0`, with
`u₁ = u 0`, `u₂ = u 1`, `lam₁ = lam 0`, `lam₂ = lam 1`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 3.1, Theorem 3.2, (3.20). -/
def SatisfiesFirstOrder (S : SystemData) (c : CostData) (u : Control) (p r : ℝ → E 3 → ℝ)
    (lam : Control) : Prop :=
  IsL1Subgradient S u lam ∧ ∀ w, IsAdmissible S w →
    0 ≤ ∫ z, ((-S.h z.1 z.2 * p z.1 z.2 + c.κ * lam 0 z.1 z.2 + c.b₃ * u 0 z.1 z.2) *
          (w 0 z.1 z.2 - u 0 z.1 z.2) +
        (r z.1 z.2 + c.κ * lam 1 z.1 z.2 + c.b₃ * u 1 z.1 z.2) * (w 1 z.1 z.2 - u 1 z.1 z.2))
      ∂(spaceTimeMeasure S.Ω S.T)

/-! ### Cones and second-order quantities -/

/-- **Feasible direction at a box-constrained control.** `v` is a feasible direction at `u` when,
for `i = 0, 1`, `v i ∈ L²(Q)` and, almost everywhere on `Q`, `v i ≥ 0` where `u i = uLow i` and
`v i ≤ 0` where `u i = uHigh i`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 3.3, (3.30) (the cone `C(u*)`). -/
def IsFeasibleDirection (S : SystemData) (u v : Control) : Prop :=
  ∀ i, MemLp (Function.uncurry (v i)) 2 (spaceTimeMeasure S.Ω S.T) ∧
    ∀ᵐ z ∂(spaceTimeMeasure S.Ω S.T),
      (u i z.1 z.2 = S.uLow i → 0 ≤ v i z.1 z.2) ∧ (u i z.1 z.2 = S.uHigh i → v i z.1 z.2 ≤ 0)

/-- **Directional derivative of the absolute value.** `absDirDeriv a b` is `b` if `a > 0`,
`-b` if `a < 0`, and `|b|` if `a = 0`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 3.3, (3.31) (the directional derivative `g'(u, v)` of `g`). -/
noncomputable def absDirDeriv (a b : ℝ) : ℝ :=
  if 0 < a then b else if a < 0 then -b else |b|

/-- **Directional derivative of the sparsity term.**
`l1DirDeriv S u v = ∬_Q ∑ᵢ absDirDeriv (u i) (v i)`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 3.3, (3.31) (the derivative `g'(u, v)`). -/
noncomputable def l1DirDeriv (S : SystemData) (u v : Control) : ℝ :=
  ∫ z, ∑ i, absDirDeriv (u i z.1 z.2) (v i z.1 z.2) ∂(spaceTimeMeasure S.Ω S.T)

/-- **First variation of the smooth cost.** For a control `u` with tumour fraction `φ`, a
direction `v` and the tumour-fraction component `ξ` of a linearized solution,
`firstVariation S c u φ v ξ = b₁ ∬_Q ξ (φ - φ̂_Q) + b₂ ∫_Ω ξ(T) (φ(T) - φ̂_Ω) + b₃ ∬_Q ∑ᵢ u i v i`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 3.1, (3.16) and Remark 3.1. -/
noncomputable def firstVariation (S : SystemData) (c : CostData) (u : Control)
    (φ : ℝ → E 3 → ℝ) (v : Control) (ξ : ℝ → E 3 → ℝ) : ℝ :=
  c.b₁ * (∫ z, ξ z.1 z.2 * (φ z.1 z.2 - c.φQ z.1 z.2) ∂(spaceTimeMeasure S.Ω S.T)) +
    c.b₂ * (∫ x in S.Ω, ξ S.T x * (φ S.T x - c.φΩ x)) +
    c.b₃ * (∫ z, ∑ i, u i z.1 z.2 * v i z.1 z.2 ∂(spaceTimeMeasure S.Ω S.T))

/-- **Second variation of the smooth cost.** For a state `(μ, φ, σ)`, adjoint components
`p, q, r`, a direction `v` and a linearized solution `(η, ξ, θ)`, with `G = σ + χ (1 - φ) - μ`,
`secondVariation = b₁ ∬_Q ξ² + b₂ ∫_Ω ξ(T)² + b₃ ∬_Q ∑ᵢ (v i)² + ∬_Q [2 P'(φ) ξ (θ - χ ξ - η)
(p - r) + P''(φ) G (p - r) ξ² - F'''(φ) ξ² q]`, where `P' = deriv P`, `P'' = deriv (deriv P)`
and `F''' = deriv (deriv (deriv (F₁ + F₂)))`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 3.3, (3.40) with `h = k = v`, and (3.50). -/
noncomputable def secondVariation (S : SystemData) (c : CostData) (μ φ σ p q r : ℝ → E 3 → ℝ)
    (v : Control) (η ξ θ : ℝ → E 3 → ℝ) : ℝ :=
  c.b₁ * (∫ z, ξ z.1 z.2 ^ 2 ∂(spaceTimeMeasure S.Ω S.T)) +
    c.b₂ * (∫ x in S.Ω, ξ S.T x ^ 2) +
    c.b₃ * (∫ z, ∑ i, v i z.1 z.2 ^ 2 ∂(spaceTimeMeasure S.Ω S.T)) +
    ∫ z, (2 * deriv S.P (φ z.1 z.2) * ξ z.1 z.2 *
            (θ z.1 z.2 - S.χ * ξ z.1 z.2 - η z.1 z.2) * (p z.1 z.2 - r z.1 z.2) +
          deriv (deriv S.P) (φ z.1 z.2) * (σ z.1 z.2 + S.χ * (1 - φ z.1 z.2) - μ z.1 z.2) *
            (p z.1 z.2 - r z.1 z.2) * ξ z.1 z.2 ^ 2 -
          deriv (deriv (deriv (S.F₁ + S.F₂))) (φ z.1 z.2) * ξ z.1 z.2 ^ 2 * q z.1 z.2)
      ∂(spaceTimeMeasure S.Ω S.T)

/-- **Critical direction for the second-order condition.** `v` is in the critical cone at the
control `u` with state `(μ, φ, σ)` when it is a feasible direction (`IsFeasibleDirection`) and
`firstVariation S c u φ v ξ + κ l1DirDeriv S u v = 0` for every linearized solution `(η, ξ, θ)` in
the direction `v` (`IsLinearizedSolution`).

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 3.3, (3.32). -/
def IsCriticalDirection (S : SystemData) (c : CostData) (u : Control) (μ φ σ : ℝ → E 3 → ℝ)
    (v : Control) : Prop :=
  IsFeasibleDirection S u v ∧ ∀ η ξ θ, IsLinearizedSolution S μ φ σ v η ξ θ →
    firstVariation S c u φ v ξ + c.κ * l1DirDeriv S u v = 0

/-! ### Proved properties -/

/-- **Derivative of the logarithmic potential.** For `-1 < r < 1`, `logPotential` has derivative
`log (1 + r) - log (1 - r)` at `r`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 1, (1.9) and the remark after it (`F'_{1,log}` is unbounded at
`±1`). -/
theorem hasDerivAt_logPotential {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt logPotential (Real.log (1 + r) - Real.log (1 - r)) r := by
  have h1 : (0 : ℝ) < 1 + r := by linarith [hr.1]
  have h2 : (0 : ℝ) < 1 - r := by linarith [hr.2]
  have hA : HasDerivAt (fun s : ℝ => 1 + s) 1 r := (hasDerivAt_id' r).const_add 1
  have hB : HasDerivAt (fun s : ℝ => 1 - s) (-1) r := (hasDerivAt_id' r).const_sub 1
  have hsum := (hA.fun_mul (hA.log h1.ne')).fun_add (hB.fun_mul (hB.log h2.ne'))
  have e1 : (1 + r) * (1 / (1 + r)) = 1 := by field_simp
  have e2 : (1 - r) * (-1 / (1 - r)) = -1 := by field_simp
  rw [e1, e2] at hsum
  unfold logPotential
  convert hsum using 1
  ring

private theorem deriv_logPotential_eventuallyEq {l : Filter ℝ}
    (hl : ∀ᶠ r in l, r ∈ Ioo (-1 : ℝ) 1) :
    deriv logPotential =ᶠ[l] fun r => Real.log (1 + r) - Real.log (1 - r) :=
  hl.mono fun _ hr => (hasDerivAt_logPotential hr).deriv

/-- **The logarithmic potential is a singular potential.** `logPotential` is convex, nonnegative
and `C⁵` on `(-1, 1)`, vanishes at `0`, and its derivative tends to `-∞` as `r → -1⁺` and to
`+∞` as `r → 1⁻`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 2, Remark 2.1 (`F₁ = F_{1,log}` satisfies (A2)). -/
theorem isSingularPotential_logPotential : IsSingularPotential logPotential := by
  have hpos1 : ∀ r ∈ Ioo (-1 : ℝ) 1, (0 : ℝ) < 1 + r := fun r hr => by linarith [hr.1]
  have hpos2 : ∀ r ∈ Ioo (-1 : ℝ) 1, (0 : ℝ) < 1 - r := fun r hr => by linarith [hr.2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine MonotoneOn.convexOn_of_deriv (convex_Ioo (-1) 1) ?_ ?_ ?_
    · exact fun r hr => (hasDerivAt_logPotential hr).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      exact fun r hr => (hasDerivAt_logPotential hr).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro a ha b hb hab
      rw [(hasDerivAt_logPotential ha).deriv, (hasDerivAt_logPotential hb).deriv]
      have e1 := Real.log_le_log (hpos1 a ha) (by linarith : 1 + a ≤ 1 + b)
      have e2 := Real.log_le_log (hpos2 b hb) (by linarith : 1 - b ≤ 1 - a)
      linarith
  · intro r hr
    have key : ∀ x : ℝ, 0 < x → x - 1 ≤ x * Real.log x := by
      intro x hx
      have hlog := Real.one_sub_inv_le_log_of_pos hx
      have hmul := mul_le_mul_of_nonneg_left hlog hx.le
      have hx' : x * (1 - x⁻¹) = x - 1 := by field_simp
      linarith
    have k1 := key (1 + r) (hpos1 r hr)
    have k2 := key (1 - r) (hpos2 r hr)
    unfold logPotential
    linarith
  · simp [logPotential]
  · have hA : ContDiffOn ℝ 5 (fun r : ℝ => 1 + r) (Ioo (-1) 1) :=
      (contDiff_const.add contDiff_id).contDiffOn
    have hB : ContDiffOn ℝ 5 (fun r : ℝ => 1 - r) (Ioo (-1) 1) :=
      (contDiff_const.sub contDiff_id).contDiffOn
    exact (hA.mul (hA.log fun r hr => (hpos1 r hr).ne')).add
      (hB.mul (hB.log fun r hr => (hpos2 r hr).ne'))
  · have hev : ∀ᶠ r in 𝓝[>] (-1 : ℝ), r ∈ Ioo (-1 : ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
    refine Tendsto.congr' (deriv_logPotential_eventuallyEq hev).symm ?_
    have hin : Tendsto (fun r : ℝ => 1 + r) (𝓝[>] (-1)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := ((by fun_prop : Continuous fun r : ℝ => 1 + r).tendsto (-1 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Ioi (-1 : ℝ)))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with r hr
        simp only [mem_Ioi] at hr ⊢
        linarith
    have hlog1 : Tendsto (fun r : ℝ => Real.log (1 + r)) (𝓝[>] (-1)) atBot :=
      Real.tendsto_log_nhdsGT_zero.comp hin
    have hlog2 : Tendsto (fun r : ℝ => -Real.log (1 - r)) (𝓝[>] (-1))
        (𝓝 (-Real.log (1 - -1))) :=
      (((continuous_sub_left (1 : ℝ)).tendsto (-1 : ℝ)).log (by norm_num)).neg.mono_left
        nhdsWithin_le_nhds
    simpa [sub_eq_add_neg] using hlog1.atBot_add hlog2
  · have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (-1 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
    refine Tendsto.congr' (deriv_logPotential_eventuallyEq hev).symm ?_
    have hin : Tendsto (fun r : ℝ => 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := ((continuous_sub_left (1 : ℝ)).tendsto (1 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with r hr
        simp only [mem_Iio, mem_Ioi] at hr ⊢
        linarith
    have hlog2 : Tendsto (fun r : ℝ => -Real.log (1 - r)) (𝓝[<] 1) atTop :=
      tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hin)
    have hlog1 : Tendsto (fun r : ℝ => Real.log (1 + r)) (𝓝[<] 1) (𝓝 (Real.log (1 + 1))) :=
      (((by fun_prop : Continuous fun r : ℝ => 1 + r).tendsto (1 : ℝ)).log (by norm_num)).mono_left
        nhdsWithin_le_nhds
    simpa [sub_eq_add_neg] using hlog1.add_atTop hlog2

/-- **The space-time measure of a bounded domain is finite.** If `Ω ⊆ ℝ³` is bounded, then
`spaceTimeMeasure Ω T` is a finite measure, for every `T : ℝ`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 1 (the bounded cylinder `Q`). -/
theorem isFiniteMeasure_spaceTimeMeasure {Ω : Set (E 3)} (hΩ : Bornology.IsBounded Ω) (T : ℝ) :
    IsFiniteMeasure (spaceTimeMeasure Ω T) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  unfold spaceTimeMeasure
  infer_instance

private theorem integrable_sum_two {ν : Measure (ℝ × E 3)} {f : Fin 2 → ℝ × E 3 → ℝ}
    (hf : ∀ i, Integrable (f i) ν) : Integrable (fun z => ∑ i, f i z) ν := by
  simp only [Fin.sum_univ_two]
  exact (hf 0).fun_add (hf 1)

private theorem abs_add_mul_sub_le {a b l : ℝ} (h1 : 0 < a → l = 1) (h2 : a < 0 → l = -1)
    (h3 : a = 0 → l ∈ Icc (-1 : ℝ) 1) : |a| + l * (b - a) ≤ |b| := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [h2 ha, abs_of_neg ha]
    linarith [neg_abs_le b]
  · obtain ⟨hl1, hl2⟩ := h3 ha
    subst ha
    have hl : |l| ≤ 1 := abs_le.2 ⟨hl1, hl2⟩
    have hb : |l * b| ≤ |b| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg b) hl
    simp only [abs_zero, sub_zero, zero_add]
    exact (le_abs_self _).trans hb
  · rw [h1 ha, abs_of_pos ha]
    linarith [le_abs_self b]

/-- **Subgradient inequality for the sparsity term.** Let `u` and `w` be controls whose
components are integrable on `Q`, and let `lam` be a subgradient of the sparsity term at `u`
(`IsL1Subgradient`). Then `g(u) + ∬_Q ∑ᵢ lam i (w i - u i) ≤ g(w)`, where `g = l1Cost S`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 3.2, (3.25). -/
theorem l1Cost_add_integral_le {S : SystemData} {u w lam : Control}
    (hu : ∀ i, Integrable (Function.uncurry (u i)) (spaceTimeMeasure S.Ω S.T))
    (hw : ∀ i, Integrable (Function.uncurry (w i)) (spaceTimeMeasure S.Ω S.T))
    (hlam : IsL1Subgradient S u lam) :
    l1Cost S u + ∫ z, ∑ i, lam i z.1 z.2 * (w i z.1 z.2 - u i z.1 z.2)
      ∂(spaceTimeMeasure S.Ω S.T) ≤ l1Cost S w := by
  set ν := spaceTimeMeasure S.Ω S.T
  have hbound : ∀ i, ∀ᵐ z ∂ν, ‖lam i z.1 z.2‖ ≤ 1 := by
    intro i
    filter_upwards [(hlam i).2] with z hz
    rw [Real.norm_eq_abs, abs_le]
    rcases lt_trichotomy (u i z.1 z.2) 0 with h | h | h
    · rw [hz.2.1 h]; norm_num
    · exact hz.2.2 h
    · rw [hz.1 h]; norm_num
  have hint_lam : ∀ i, Integrable
      (fun z : ℝ × E 3 => lam i z.1 z.2 * (w i z.1 z.2 - u i z.1 z.2)) ν :=
    fun i => ((hw i).sub' (hu i)).bdd_mul (hlam i).1.aestronglyMeasurable (hbound i)
  have hint_u : Integrable (fun z : ℝ × E 3 => ∑ i, |u i z.1 z.2|) ν :=
    integrable_sum_two (f := fun i z => |u i z.1 z.2|) fun i => (hu i).abs
  have hint_w : Integrable (fun z : ℝ × E 3 => ∑ i, |w i z.1 z.2|) ν :=
    integrable_sum_two (f := fun i z => |w i z.1 z.2|) fun i => (hw i).abs
  have hint_l : Integrable
      (fun z : ℝ × E 3 => ∑ i, lam i z.1 z.2 * (w i z.1 z.2 - u i z.1 z.2)) ν :=
    integrable_sum_two (f := fun i z => lam i z.1 z.2 * (w i z.1 z.2 - u i z.1 z.2)) hint_lam
  unfold l1Cost
  rw [← integral_add hint_u hint_l]
  refine integral_mono_ae (hint_u.fun_add hint_l) hint_w ?_
  have hall : ∀ᵐ z ∂ν, ∀ i, (0 < u i z.1 z.2 → lam i z.1 z.2 = 1) ∧
      (u i z.1 z.2 < 0 → lam i z.1 z.2 = -1) ∧ (u i z.1 z.2 = 0 → lam i z.1 z.2 ∈ Icc (-1) 1) :=
    ae_all_iff.2 fun i => (hlam i).2
  filter_upwards [hall] with z hz
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_mul_sub_le (hz i).1 (hz i).2.1 (hz i).2.2

private theorem tendsto_abs_slope (a b : ℝ) :
    Tendsto (fun τ : ℝ => (|a + τ * b| - |a|) / τ) (𝓝[>] 0) (𝓝 (absDirDeriv a b)) := by
  have hc : Tendsto (fun τ : ℝ => a + τ * b) (𝓝[>] 0) (𝓝 a) := by
    have := ((by fun_prop : Continuous fun τ : ℝ => a + τ * b).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have hτ : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ := self_mem_nhdsWithin
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hneg : ∀ᶠ τ in 𝓝[>] (0 : ℝ), a + τ * b < 0 := hc.eventually (gt_mem_nhds ha)
    have hval : absDirDeriv a b = -b := by
      simp [absDirDeriv, not_lt.2 ha.le, ha]
    rw [hval]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hneg, hτ] with τ h1 h2
    rw [abs_of_neg h1, abs_of_neg ha]
    field_simp
    ring
  · subst ha
    have hval : absDirDeriv 0 b = |b| := by simp [absDirDeriv]
    rw [hval]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hτ] with τ h2
    rw [zero_add, abs_zero, sub_zero, abs_mul, abs_of_pos h2]
    field_simp
  · have hpos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < a + τ * b := hc.eventually (lt_mem_nhds ha)
    have hval : absDirDeriv a b = b := by simp [absDirDeriv, ha]
    rw [hval]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpos, hτ] with τ h1 h2
    rw [abs_of_pos h1, abs_of_pos ha]
    field_simp
    ring

/-- **One-sided directional derivative of the sparsity term.** Let `u` and `v` be controls whose
components are integrable on `Q`. Then `(g(u + τ v) - g(u)) / τ → l1DirDeriv S u v` as `τ → 0⁺`,
where `g = l1Cost S`; that is, `l1DirDeriv S u v` is the directional derivative `g'(u, v)`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 3.3, (3.31). -/
theorem tendsto_l1Cost_slope {S : SystemData} {u v : Control}
    (hu : ∀ i, Integrable (Function.uncurry (u i)) (spaceTimeMeasure S.Ω S.T))
    (hv : ∀ i, Integrable (Function.uncurry (v i)) (spaceTimeMeasure S.Ω S.T)) :
    Tendsto (fun τ : ℝ => (l1Cost S (u + τ • v) - l1Cost S u) / τ) (𝓝[>] 0)
      (𝓝 (l1DirDeriv S u v)) := by
  set ν := spaceTimeMeasure S.Ω S.T
  have hshift : ∀ (τ : ℝ) i, Integrable (fun z : ℝ × E 3 => |u i z.1 z.2 + τ * v i z.1 z.2|) ν :=
    fun τ i => ((hu i).fun_add ((hv i).const_mul τ)).abs
  have hterm : ∀ (τ : ℝ) i, Integrable
      (fun z : ℝ × E 3 => (|u i z.1 z.2 + τ * v i z.1 z.2| - |u i z.1 z.2|) / τ) ν :=
    fun τ i => ((hshift τ i).sub' (hu i).abs).div_const τ
  have hF : ∀ τ : ℝ, (l1Cost S (u + τ • v) - l1Cost S u) / τ =
      ∫ z, ∑ i, (|u i z.1 z.2 + τ * v i z.1 z.2| - |u i z.1 z.2|) / τ ∂ν := by
    intro τ
    have h1 : Integrable (fun z : ℝ × E 3 => ∑ i, |u i z.1 z.2 + τ * v i z.1 z.2|) ν :=
      integrable_sum_two (f := fun i z => |u i z.1 z.2 + τ * v i z.1 z.2|) (hshift τ)
    have h2 : Integrable (fun z : ℝ × E 3 => ∑ i, |u i z.1 z.2|) ν :=
      integrable_sum_two (f := fun i z => |u i z.1 z.2|) fun i => (hu i).abs
    unfold l1Cost
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← integral_sub h1 h2, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [← Finset.sum_sub_distrib, Finset.sum_div]
  simp_rw [hF]
  unfold l1DirDeriv
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ∑ i, |v i z.1 z.2|)
    (Eventually.of_forall fun τ =>
      (integrable_sum_two (f := fun i z => (|u i z.1 z.2 + τ * v i z.1 z.2| - |u i z.1 z.2|) / τ)
        (hterm τ)).aestronglyMeasurable) ?_
    (integrable_sum_two (f := fun i z => |v i z.1 z.2|) fun i => (hv i).abs) ?_
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    refine ae_of_all _ fun z => ?_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
    calc |(|u i z.1 z.2 + τ * v i z.1 z.2| - |u i z.1 z.2|)|
        ≤ |(u i z.1 z.2 + τ * v i z.1 z.2) - u i z.1 z.2| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |v i z.1 z.2| * τ := by
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hτ, mul_comm]
  · refine ae_of_all _ fun z => ?_
    simp only [Fin.sum_univ_two]
    exact (tendsto_abs_slope _ _).add (tendsto_abs_slope _ _)

end Domains.Biology.CancerGenomics.SparsePhaseFieldControl
