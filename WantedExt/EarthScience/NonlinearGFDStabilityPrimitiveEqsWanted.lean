/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Nonlinear GFD stability and the primitive equations

Formal target statements for two results on large-scale geophysical flows:

1. **Arnol'd's first and second nonlinear stability theorems** (Arnol'd 1965, 1966): a steady
   two-dimensional Euler or equivalent-barotropic quasi-geostrophic flow with `ψ_s = Φ(q_s)`
   and `Φ'` bounded away from zero, positive or sufficiently negative, is Lyapunov stable in an
   energy–enstrophy norm.
2. **Cao–Titi global well-posedness of the 3D viscous primitive equations** (Cao and Titi
   2007): unique global strong solutions for arbitrary `H¹` initial data.

The plane is modelled as `ℝ × ℝ` and the layer as `(ℝ × ℝ) × ℝ`, with Lebesgue (product)
measure. Partial derivatives are written in coordinates; no norm of these product spaces enters
a statement except in comparable boundary strips. Sobolev regularity is encoded by explicit
weak-derivative witnesses (`IsWeakDirDeriv`), and boundary traces of `H¹` functions by the
averaged-strip characterization `HasZeroTraceAlong`.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology

namespace WantedExt.EarthScience.NonlinearGFDStabilityPrimitiveEqsWanted

noncomputable section

/-! ### Plane calculus and domains -/

/-- Partial derivative `∂ₓ f(x) = Df(x) (1, 0)` of a scalar field on the plane `ℝ × ℝ`. -/
def pdx (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ f x (1, 0)

/-- Partial derivative `∂_y f(x) = Df(x) (0, 1)` of a scalar field on the plane `ℝ × ℝ`. -/
def pdy (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ f x (0, 1)

/-- Planar Laplacian `Δf = ∂ₓ² f + ∂_y² f`. -/
def lap2 (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  pdx (pdx f) x + pdy (pdy f) x

/-- Squared Euclidean gradient `|∇f|² = (∂ₓ f)² + (∂_y f)²` on the plane. -/
def gradSq2 (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  pdx f x ^ 2 + pdy f x ^ 2

/-- `ϱ` is a `C^∞` defining function of the plane domain `D`: `ϱ ∈ C^k` for every `k ∈ ℕ`,
`D = {ϱ < 0}`, and `∇ϱ ≠ 0` on `{ϱ = 0}` (so `∂D = {ϱ = 0}` is a `C^∞` curve with outward
normal `∇ϱ / |∇ϱ|`). -/
def IsDefiningFunction (D : Set (ℝ × ℝ)) (ϱ : ℝ × ℝ → ℝ) : Prop :=
  (∀ n : ℕ, ContDiff ℝ n ϱ) ∧ D = {x | ϱ x < 0} ∧ ∀ x, ϱ x = 0 → fderiv ℝ ϱ x ≠ 0

/-- Bounded plane domain (connected open set) with `C^∞` boundary. -/
def IsSmoothBoundedPlaneDomain (D : Set (ℝ × ℝ)) : Prop :=
  IsConnected D ∧ Bornology.IsBounded D ∧ ∃ ϱ : ℝ × ℝ → ℝ, IsDefiningFunction D ϱ

/-- Rayleigh quotients `∫ |∇φ|² / ∫ φ²` of nonzero `C¹` functions `φ` with compact support in
`D`. -/
def dirichletRayleighQuotients (D : Set (ℝ × ℝ)) : Set ℝ :=
  {r | ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D ∧ φ ≠ 0 ∧
    r = (∫ x, gradSq2 φ x) / ∫ x, φ x ^ 2}

/-- Smallest eigenvalue `λ₁` of `-Δ` on `D` with homogeneous Dirichlet boundary condition, by
its variational characterization `λ₁ = inf {∫ |∇φ|² / ∫ φ² : φ ∈ C¹_c(D), φ ≠ 0}`. -/
def dirichletFirstEigenvalue (D : Set (ℝ × ℝ)) : ℝ :=
  sInf (dirichletRayleighQuotients D)

/-! ### Arnol'd stability -/

/-- Classical solution on `[0, T)` of `∂ₜq + u · ∇q = 0`, `q = Δψ - κ²ψ + b`,
`u = (-∂_y ψ, ∂ₓ ψ)`, in `D`: `ψ` is jointly `C¹` on `[0, T) × D̄` and `ψ(·, t) ∈ C²(D̄)` with
`ψ(·, t) = 0` on `∂D`; `q ∈ C¹([0, T) × D̄)`; and the relation and evolution equation hold
(evolution for `0 < t < T`, one-sided at `t = 0` by continuity), in `D` and hence on `D̄`. -/
def IsClassicalQGSolution (D : Set (ℝ × ℝ)) (κ : ℝ) (b : ℝ × ℝ → ℝ) (T : ℝ)
    (ψ q : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => ψ z.1 z.2) (Ico 0 T ×ˢ closure D) ∧
  (∀ t ∈ Ico 0 T, ContDiffOn ℝ 2 (ψ t) (closure D)) ∧
  (∀ t ∈ Ico 0 T, ∀ x ∈ frontier D, ψ t x = 0) ∧
  ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => q z.1 z.2) (Ico 0 T ×ˢ closure D) ∧
  (∀ t ∈ Ico 0 T, ∀ x ∈ D, q t x = lap2 (ψ t) x - κ ^ 2 * ψ t x + b x) ∧
  ∀ t ∈ Ioo 0 T, ∀ x ∈ D,
    deriv (fun τ => q τ x) t - pdy (ψ t) x * pdx (q t) x + pdx (ψ t) x * pdy (q t) x = 0

/-- Perturbation energy `E(t) = ∫_D (|∇ψ'|² + κ² ψ'²)`, `ψ' = ψ(·, t) - ψ_s`. -/
def perturbationEnergy (D : Set (ℝ × ℝ)) (κ : ℝ) (ψ : ℝ → ℝ × ℝ → ℝ) (ψs : ℝ × ℝ → ℝ)
    (t : ℝ) : ℝ :=
  ∫ x in D, (gradSq2 (fun y => ψ t y - ψs y) x + κ ^ 2 * (ψ t x - ψs x) ^ 2)

/-- Perturbation enstrophy `Z(t) = ∫_D q'²`, `q' = q(·, t) - q_s`. -/
def perturbationEnstrophy (D : Set (ℝ × ℝ)) (q : ℝ → ℝ × ℝ → ℝ) (qs : ℝ × ℝ → ℝ) (t : ℝ) :
    ℝ :=
  ∫ x in D, (q t x - qs x) ^ 2

/-- **Arnol'd's first and second nonlinear stability theorems.**
Let `D ⊂ ℝ²` be a bounded simply connected domain with `C^∞` boundary, `λ₁ > 0` the first
Dirichlet eigenvalue of `-Δ` on `D`, `κ ≥ 0`, `b ∈ C¹(D̄)`. Let `ψ_s ∈ C²(D̄)`, `ψ_s = 0` on
`∂D`, `q_s = Δψ_s - κ²ψ_s + b ∈ C¹(D̄)`, and `ψ_s = Φ(q_s)` on `D̄` for some `Φ ∈ C¹(ℝ)`.
For a classical solution `(ψ, q)` on `[0, T)` of `∂ₜq + u · ∇q = 0` (the 2D Euler equation in
vorticity form when `κ = 0`, `b = 0`; the equivalent-barotropic QG equation in general), with
`E` and `Z` the perturbation energy and enstrophy:
(a) if `0 < c ≤ Φ' ≤ C` on `ℝ`, then `E(t) + c Z(t) ≤ E(0) + C Z(0)` for all `t ∈ [0, T)`;
(b) if `C ≥ c > (λ₁ + κ²)⁻¹` and `c ≤ -Φ' ≤ C` on `ℝ`, then
`(c - (λ₁ + κ²)⁻¹) Z(t) ≤ C Z(0)` for all `t ∈ [0, T)`.
Solutions on `[0, ∞)` are covered by applying the statement on every `[0, T)`.

Sources: V. I. Arnol'd, *Conditions for nonlinear stability of stationary plane curvilinear
flows of an ideal fluid*, Doklady Akademii Nauk SSSR 162 (1965); V. I. Arnol'd, *On an a
priori estimate in the theory of hydrodynamical stability*, Izvestiya Vysshikh Uchebnykh
Zavedenii, Matematika (1966); D. D. Holm, J. E. Marsden, T. Ratiu and A. Weinstein,
*Nonlinear stability of fluid and plasma equilibria*, Physics Reports 123 (1985);
M. E. McIntyre and T. G. Shepherd, Journal of Fluid Mechanics 181 (1987); V. I. Arnold and
B. A. Khesin, *Topological Methods in Hydrodynamics*, Springer (1998). -/
public theorem_wanted arnold_nonlinear_stability_theorems
    (D : Set (ℝ × ℝ)) (hD : IsSmoothBoundedPlaneDomain D) (hDsc : SimplyConnectedSpace D)
    (κ : ℝ) (hκ : 0 ≤ κ) (b : ℝ × ℝ → ℝ) (hb : ContDiffOn ℝ 1 b (closure D))
    (ψs qs : ℝ × ℝ → ℝ) (hψs : ContDiffOn ℝ 2 ψs (closure D))
    (hψs0 : ∀ x ∈ frontier D, ψs x = 0) (hqs : ContDiffOn ℝ 1 qs (closure D))
    (hqs_def : ∀ x ∈ D, qs x = lap2 ψs x - κ ^ 2 * ψs x + b x)
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ 1 Φ) (hψsΦ : ∀ x ∈ closure D, ψs x = Φ (qs x)) :
    (∀ c C : ℝ, 0 < c → c ≤ C → (∀ s : ℝ, c ≤ deriv Φ s ∧ deriv Φ s ≤ C) →
      ∀ (T : ℝ) (ψ q : ℝ → ℝ × ℝ → ℝ), 0 < T → IsClassicalQGSolution D κ b T ψ q →
        ∀ t ∈ Ico 0 T,
          perturbationEnergy D κ ψ ψs t + c * perturbationEnstrophy D q qs t ≤
            perturbationEnergy D κ ψ ψs 0 + C * perturbationEnstrophy D q qs 0) ∧
    (∀ c C : ℝ, (dirichletFirstEigenvalue D + κ ^ 2)⁻¹ < c → c ≤ C →
      (∀ s : ℝ, c ≤ -deriv Φ s ∧ -deriv Φ s ≤ C) →
      ∀ (T : ℝ) (ψ q : ℝ → ℝ × ℝ → ℝ), 0 < T → IsClassicalQGSolution D κ b T ψ q →
        ∀ t ∈ Ico 0 T,
          (c - (dirichletFirstEigenvalue D + κ ^ 2)⁻¹) * perturbationEnstrophy D q qs t ≤
            C * perturbationEnstrophy D q qs 0)

/-! ### Sobolev encoding for the primitive equations -/

/-- Points `X = ((x, y), z)` of the layer `ℝ² × ℝ`. -/
abbrev Layer3 : Type := (ℝ × ℝ) × ℝ

/-- Coordinate directions `e_x = ((1, 0), 0)`, `e_y = ((0, 1), 0)`, `e_z = ((0, 0), 1)`. -/
def layerDir : Fin 3 → Layer3 :=
  ![((1, 0), 0), ((0, 1), 0), ((0, 0), 1)]

/-- The ocean layer `Ω = M × (-h, 0)`. -/
def layerDomain (M : Set (ℝ × ℝ)) (h : ℝ) : Set Layer3 :=
  M ×ˢ Ioo (-h) 0

/-- `f` is square integrable for `μ`: a.e. strongly measurable with `∫ f² dμ < ∞`. -/
def IsSqIntegrable {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) : Prop :=
  AEStronglyMeasurable f μ ∧ Integrable (fun x => f x ^ 2) μ

/-- Test function on an open set `U`: `C^k` for every `k ∈ ℕ`, compactly supported in `U`. -/
def IsTestFunction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set E)
    (φ : E → ℝ) : Prop :=
  (∀ n : ℕ, ContDiff ℝ n φ) ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-- `g` is the weak derivative of `f` in direction `e` on `U`: `f` and `g` are integrable on
every compact subset of `U`, and `∫_U f ∂ₑφ = -∫_U g φ` for every test function `φ` on `U`. -/
def IsWeakDirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    (U : Set E) (e : E) (f g : E → ℝ) : Prop :=
  (∀ K ⊆ U, IsCompact K → IntegrableOn f K ∧ IntegrableOn g K) ∧
    ∀ φ : E → ℝ, IsTestFunction U φ →
      ∫ x in U, f x * fderiv ℝ φ x e = -∫ x in U, g x * φ x

/-- `g ∈ H¹(Ω)` with weak gradient `(dg 0, dg 1, dg 2) = (∂ₓ g, ∂_y g, ∂_z g) ∈ L²(Ω)³`. -/
def IsH1 (Ω : Set Layer3) (g : Layer3 → ℝ) (dg : Fin 3 → Layer3 → ℝ) : Prop :=
  IsSqIntegrable (volume.restrict Ω) g ∧ ∀ i : Fin 3,
    IsSqIntegrable (volume.restrict Ω) (dg i) ∧ IsWeakDirDeriv Ω (layerDir i) g (dg i)

/-- Top boundary strip `{z > -ε}` near `Γ_u = M × {0}`. -/
def topStrip (ε : ℝ) : Set Layer3 :=
  {X | -ε < X.2}

/-- Bottom boundary strip `{z < -h + ε}` near `Γ_b = M × {-h}`. -/
def bottomStrip (h ε : ℝ) : Set Layer3 :=
  {X | X.2 < -h + ε}

/-- Side boundary strip `{((x, y), z) : dist((x, y), ℝ² ∖ M) < ε}` near
`Γ_s = ∂M × [-h, 0]`. -/
def sideStrip (M : Set (ℝ × ℝ)) (ε : ℝ) : Set Layer3 :=
  {X | ∃ y ∉ M, dist X.1 y < ε}

/-- Zero boundary trace in the averaged sense: `ε⁻¹ ∫_{Ω ∩ S ε} |g| → 0` as `ε → 0⁺`. For
`g ∈ H¹(Ω)` and the strips `S ε` of a smooth boundary piece `Γ`, the limit is
`∫_Γ |tr g| dσ` up to a bounded positive factor, so this says `tr g = 0` on `Γ`. -/
def HasZeroTraceAlong (Ω : Set Layer3) (S : ℝ → Set Layer3) (g : Layer3 → ℝ) : Prop :=
  Tendsto (fun ε : ℝ => ε⁻¹ * ∫ X in Ω ∩ S ε, |g X|) (𝓝[>] 0) (𝓝 0)

/-- A time-dependent scalar field on the layer with candidate weak derivatives. -/
structure LayerField where
  /-- the field `f(t, X)` -/
  val : ℝ → Layer3 → ℝ
  /-- first spatial derivatives `∂ᵢ f(t, X)`, `i = x, y, z` -/
  d : Fin 3 → ℝ → Layer3 → ℝ
  /-- second spatial derivatives `∂ⱼ ∂ᵢ f(t, X)` -/
  dd : Fin 3 → Fin 3 → ℝ → Layer3 → ℝ
  /-- time derivative `∂ₜ f(t, X)` -/
  dt : ℝ → Layer3 → ℝ

/-- Strong-solution regularity on `[0, t_f]`:
`f ∈ C([0, t_f]; H¹(Ω)) ∩ L²(0, t_f; H²(Ω))` and `∂ₜ f ∈ L²(0, t_f; L²(Ω))`, i.e. `f(t) ∈ H¹`
for every `t` with `t ↦ (f(t), ∇f(t))` continuous in `L²(Ω)`; `∇f(t) ∈ H¹` with second weak
derivatives `dd` for a.e. `t`; `f, ∇f, ∇²f, ∂ₜ f ∈ L²((0, t_f) × Ω)`; and `dt` is the weak time
derivative of `f` on `(0, t_f) × Ω`. -/
def IsStrongRegularField (Ω : Set Layer3) (tf : ℝ) (F : LayerField) : Prop :=
  (∀ t ∈ Icc 0 tf, IsH1 Ω (F.val t) (fun i => F.d i t)) ∧
  (∀ t ∈ Icc 0 tf, Tendsto
      (fun s => ∫ X in Ω,
        ((F.val s X - F.val t X) ^ 2 + ∑ i : Fin 3, (F.d i s X - F.d i t X) ^ 2))
      (𝓝[Icc 0 tf] t) (𝓝 0)) ∧
  (∀ᵐ t ∂(volume.restrict (Ioo 0 tf)), ∀ i j : Fin 3,
      IsWeakDirDeriv Ω (layerDir j) (F.d i t) (F.dd i j t)) ∧
  IsSqIntegrable (volume.restrict (Ioo 0 tf ×ˢ Ω)) (fun z : ℝ × Layer3 => F.val z.1 z.2) ∧
  (∀ i : Fin 3,
    IsSqIntegrable (volume.restrict (Ioo 0 tf ×ˢ Ω)) (fun z : ℝ × Layer3 => F.d i z.1 z.2)) ∧
  (∀ i j : Fin 3, IsSqIntegrable (volume.restrict (Ioo 0 tf ×ˢ Ω))
    (fun z : ℝ × Layer3 => F.dd i j z.1 z.2)) ∧
  IsSqIntegrable (volume.restrict (Ioo 0 tf ×ˢ Ω)) (fun z : ℝ × Layer3 => F.dt z.1 z.2) ∧
  IsWeakDirDeriv (Ioo 0 tf ×ˢ Ω) ((1, 0) : ℝ × Layer3)
    (fun z : ℝ × Layer3 => F.val z.1 z.2) (fun z : ℝ × Layer3 => F.dt z.1 z.2)

/-- Initial data `(v₀, T₀) = ((v₀₁, v₀₂), T₀)` with candidate weak gradients. -/
structure PrimitiveInitialData where
  /-- first horizontal velocity component `v₀₁` -/
  v₁ : Layer3 → ℝ
  /-- second horizontal velocity component `v₀₂` -/
  v₂ : Layer3 → ℝ
  /-- initial temperature `T₀` -/
  θ : Layer3 → ℝ
  /-- weak gradient of `v₀₁` -/
  dv₁ : Fin 3 → Layer3 → ℝ
  /-- weak gradient of `v₀₂` -/
  dv₂ : Fin 3 → Layer3 → ℝ
  /-- weak gradient of `T₀` -/
  dθ : Fin 3 → Layer3 → ℝ

/-- Admissible initial data: `v₀ ∈ H¹(Ω)²`, `T₀ ∈ H¹(Ω)`, `∇ · ∫_{-h}^0 v₀ dz = 0` a.e. in
`M`, and `v₀ · n = 0` on `Γ_s` (with the outward normal direction `∇ϱ` of `∂M`). -/
def IsAdmissibleInitialData (M : Set (ℝ × ℝ)) (ϱ : ℝ × ℝ → ℝ) (h : ℝ)
    (a : PrimitiveInitialData) : Prop :=
  IsH1 (layerDomain M h) a.v₁ a.dv₁ ∧ IsH1 (layerDomain M h) a.v₂ a.dv₂ ∧
  IsH1 (layerDomain M h) a.θ a.dθ ∧
  (∀ᵐ x ∂(volume.restrict M), ∫ ξ in (-h)..0, (a.dv₁ 0 (x, ξ) + a.dv₂ 1 (x, ξ)) = 0) ∧
  HasZeroTraceAlong (layerDomain M h) (sideStrip M)
    (fun X => pdx ϱ X.1 * a.v₁ X + pdy ϱ X.1 * a.v₂ X)

/-- Squared `H¹(Ω)` distance `‖v₀ - v₀'‖²_{H¹} + ‖T₀ - T₀'‖²_{H¹}` between initial data. -/
def initialDataDistSq (Ω : Set Layer3) (a b : PrimitiveInitialData) : ℝ :=
  ∫ X in Ω, ((a.v₁ X - b.v₁ X) ^ 2 + (a.v₂ X - b.v₂ X) ^ 2 + (a.θ X - b.θ X) ^ 2 +
    ∑ i : Fin 3, ((a.dv₁ i X - b.dv₁ i X) ^ 2 + (a.dv₂ i X - b.dv₂ i X) ^ 2 +
      (a.dθ i X - b.dθ i X) ^ 2))

/-- Diagnostic vertical velocity `w(t, x, y, z) = -∫_{-h}^z (∂ₓ v₁ + ∂_y v₂)(t, x, y, ξ) dξ`,
so that `∇ · v + ∂_z w = 0` and `w = 0` on `Γ_b`. -/
def verticalVelocity (h : ℝ) (V₁ V₂ : LayerField) (t : ℝ) (X : Layer3) : ℝ :=
  -∫ ξ in (-h)..X.2, (V₁.d 0 t (X.1, ξ) + V₂.d 1 t (X.1, ξ))

/-- Residual of the first horizontal momentum equation
`∂ₜv₁ + v₁ ∂ₓv₁ + v₂ ∂_y v₁ + w ∂_z v₁ + ∂ₓ p - f v₂ - ν_h Δ v₁ - ν_v ∂_z² v₁`, with
`f = f₀ + β y` and `Δ = ∂ₓ² + ∂_y²`. -/
def momentumResidual₁ (h νh νv f₀ β : ℝ) (V₁ V₂ : LayerField) (px : ℝ → Layer3 → ℝ)
    (t : ℝ) (X : Layer3) : ℝ :=
  V₁.dt t X + V₁.val t X * V₁.d 0 t X + V₂.val t X * V₁.d 1 t X +
    verticalVelocity h V₁ V₂ t X * V₁.d 2 t X + px t X - (f₀ + β * X.1.2) * V₂.val t X -
    νh * (V₁.dd 0 0 t X + V₁.dd 1 1 t X) - νv * V₁.dd 2 2 t X

/-- Residual of the second horizontal momentum equation
`∂ₜv₂ + v₁ ∂ₓv₂ + v₂ ∂_y v₂ + w ∂_z v₂ + ∂_y p + f v₁ - ν_h Δ v₂ - ν_v ∂_z² v₂`
(`f k × v = (-f v₂, f v₁)`). -/
def momentumResidual₂ (h νh νv f₀ β : ℝ) (V₁ V₂ : LayerField) (py : ℝ → Layer3 → ℝ)
    (t : ℝ) (X : Layer3) : ℝ :=
  V₂.dt t X + V₁.val t X * V₂.d 0 t X + V₂.val t X * V₂.d 1 t X +
    verticalVelocity h V₁ V₂ t X * V₂.d 2 t X + py t X + (f₀ + β * X.1.2) * V₁.val t X -
    νh * (V₂.dd 0 0 t X + V₂.dd 1 1 t X) - νv * V₂.dd 2 2 t X

/-- Residual of the heat equation
`∂ₜT + v₁ ∂ₓT + v₂ ∂_y T + w ∂_z T - κ_h ΔT - κ_v ∂_z² T - Q`. -/
def heatResidual (h κh κv : ℝ) (Q : Layer3 → ℝ) (V₁ V₂ Θ : LayerField) (t : ℝ)
    (X : Layer3) : ℝ :=
  Θ.dt t X + V₁.val t X * Θ.d 0 t X + V₂.val t X * Θ.d 1 t X +
    verticalVelocity h V₁ V₂ t X * Θ.d 2 t X - κh * (Θ.dd 0 0 t X + Θ.dd 1 1 t X) -
    κv * Θ.dd 2 2 t X - Q X

/-- Boundary conditions of the primitive equations at time `t`, in the trace sense:
`∂_z v = 0`, `∂_z T + α T = 0` on `Γ_u`; `∂_z v = 0`, `∂_z T = 0` on `Γ_b`; and on `Γ_s`,
with the outward normal direction `N = ∇ϱ` of `∂M`: `v · N = 0`, `(∂_N v) × N = 0` (i.e.
`N₂ (N · ∇v₁) - N₁ (N · ∇v₂) = 0`) and `∂_N T = 0`. (`w = 0` on `Γ_b` holds by the definition
of `w`; `w = 0` on `Γ_u` is the barotropic constraint.) -/
def PrimitiveBoundaryConditions (M : Set (ℝ × ℝ)) (ϱ : ℝ × ℝ → ℝ) (h α : ℝ)
    (V₁ V₂ Θ : LayerField) (t : ℝ) : Prop :=
  HasZeroTraceAlong (layerDomain M h) topStrip (V₁.d 2 t) ∧
  HasZeroTraceAlong (layerDomain M h) topStrip (V₂.d 2 t) ∧
  HasZeroTraceAlong (layerDomain M h) topStrip (fun X => Θ.d 2 t X + α * Θ.val t X) ∧
  HasZeroTraceAlong (layerDomain M h) (bottomStrip h) (V₁.d 2 t) ∧
  HasZeroTraceAlong (layerDomain M h) (bottomStrip h) (V₂.d 2 t) ∧
  HasZeroTraceAlong (layerDomain M h) (bottomStrip h) (Θ.d 2 t) ∧
  HasZeroTraceAlong (layerDomain M h) (sideStrip M)
    (fun X => pdx ϱ X.1 * V₁.val t X + pdy ϱ X.1 * V₂.val t X) ∧
  HasZeroTraceAlong (layerDomain M h) (sideStrip M)
    (fun X => pdy ϱ X.1 * (pdx ϱ X.1 * V₁.d 0 t X + pdy ϱ X.1 * V₁.d 1 t X) -
      pdx ϱ X.1 * (pdx ϱ X.1 * V₂.d 0 t X + pdy ϱ X.1 * V₂.d 1 t X)) ∧
  HasZeroTraceAlong (layerDomain M h) (sideStrip M)
    (fun X => pdx ϱ X.1 * Θ.d 0 t X + pdy ϱ X.1 * Θ.d 1 t X)

/-- `(v, T) = ((V₁, V₂), Θ)` is a strong solution on `[0, t_f]` of the viscous primitive
equations in `Ω = M × (-h, 0)` with initial data `a`: strong regularity of each field;
`v(0) = v₀`, `T(0) = T₀` a.e.; the constraint `∫_{-h}^0 ∇ · v dz = 0` (i.e. `w = 0` on `Γ_u`)
and the boundary conditions for a.e. `t`; and a pressure `p` with weak horizontal gradient
`(px, py)` and hydrostatic balance `∂_z p = -T` such that both momentum equations and the heat
equation hold a.e. in `(0, t_f) × Ω`. -/
def IsPrimitiveStrongSolution (M : Set (ℝ × ℝ)) (ϱ : ℝ × ℝ → ℝ) (h νh νv κh κv α f₀ β : ℝ)
    (Q : Layer3 → ℝ) (a : PrimitiveInitialData) (tf : ℝ) (V₁ V₂ Θ : LayerField) : Prop :=
  IsStrongRegularField (layerDomain M h) tf V₁ ∧
  IsStrongRegularField (layerDomain M h) tf V₂ ∧
  IsStrongRegularField (layerDomain M h) tf Θ ∧
  V₁.val 0 =ᵐ[volume.restrict (layerDomain M h)] a.v₁ ∧
  V₂.val 0 =ᵐ[volume.restrict (layerDomain M h)] a.v₂ ∧
  Θ.val 0 =ᵐ[volume.restrict (layerDomain M h)] a.θ ∧
  (∀ᵐ t ∂(volume.restrict (Ioo 0 tf)), (∀ᵐ x ∂(volume.restrict M),
      ∫ ξ in (-h)..0, (V₁.d 0 t (x, ξ) + V₂.d 1 t (x, ξ)) = 0) ∧
    PrimitiveBoundaryConditions M ϱ h α V₁ V₂ Θ t) ∧
  ∃ p px py : ℝ → Layer3 → ℝ,
    (∀ᵐ t ∂(volume.restrict (Ioo 0 tf)),
      IsWeakDirDeriv (layerDomain M h) (layerDir 0) (p t) (px t) ∧
      IsWeakDirDeriv (layerDomain M h) (layerDir 1) (p t) (py t) ∧
      IsWeakDirDeriv (layerDomain M h) (layerDir 2) (p t) (fun X => -Θ.val t X)) ∧
    ∀ᵐ z ∂(volume.restrict (Ioo 0 tf ×ˢ layerDomain M h)),
      momentumResidual₁ h νh νv f₀ β V₁ V₂ px z.1 z.2 = 0 ∧
      momentumResidual₂ h νh νv f₀ β V₁ V₂ py z.1 z.2 = 0 ∧
      heatResidual h κh κv Q V₁ V₂ Θ z.1 z.2 = 0

/-- **Cao–Titi global well-posedness theorem for the primitive equations.**
Let `M ⊂ ℝ²` be a bounded domain with smooth boundary (defining function `ϱ`), `h > 0`,
`Ω = M × (-h, 0)`, positive constants `ν_h, ν_v, κ_h, κ_v, α`, real `f₀, β` with
`f = f₀ + β y`, and `Q ∈ H¹(Ω)`. Consider the viscous primitive equations (nondimensional form
of Cao and Titi, hydrostatic balance `∂_z p + T = 0`)
`∂ₜv + (v · ∇)v + w ∂_z v + ∇p + f k × v - ν_h Δv - ν_v ∂_z² v = 0`, `∂_z p + T = 0`,
`∇ · v + ∂_z w = 0`, `∂ₜT + v · ∇T + w ∂_z T - κ_h ΔT - κ_v ∂_z² T = Q`, with
`∂_z v = 0, w = 0, ∂_z T + α T = 0` on `Γ_u`; `∂_z v = 0, w = 0, ∂_z T = 0` on `Γ_b`;
`v · n = 0, ∂_n v × n = 0, ∂_n T = 0` on `Γ_s`. Let `v₀ ∈ H¹(Ω)²` with
`∇ · ∫_{-h}^0 v₀ dz = 0` in `M` and `v₀ · n = 0` on `Γ_s`, and `T₀ ∈ H¹(Ω)`. Then for every
`t_f > 0`:
1. there exists a strong solution on `[0, t_f]` (`v, T ∈ C([0, t_f]; H¹) ∩ L²(0, t_f; H²)`,
   `∂ₜv, ∂ₜT ∈ L²(0, t_f; L²)`, with diagnostic `w` and a pressure `p`, satisfying the system
   a.e. and the boundary and initial conditions in the trace sense);
2. it is unique: two strong solutions agree a.e. in `Ω` at every `t ∈ [0, t_f]`;
3. it depends continuously on the initial data: if `H¹`-admissible data converge in `H¹`, the
   corresponding strong solutions converge in `C([0, t_f]; L²(Ω))`.

Sources: C. Cao and E. S. Titi, *Global well-posedness of the three-dimensional viscous
primitive equations of large scale ocean and atmosphere dynamics*, Annals of Mathematics 166
(2007); J.-L. Lions, R. Temam and S. Wang, *New formulations of the primitive equations of
atmosphere and applications* and *On the equations of the large-scale ocean*, Nonlinearity 5
(1992); G. M. Kobelkov, Comptes Rendus Mathématique 343 (2006); I. Kukavica and M. Ziane,
*On the regularity of the primitive equations of the ocean*, Nonlinearity 20 (2007);
G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press
(2017). -/
public theorem_wanted cao_titi_primitive_equations_well_posedness
    (M : Set (ℝ × ℝ)) (ϱ : ℝ × ℝ → ℝ) (hMc : IsConnected M) (hMb : Bornology.IsBounded M)
    (hϱ : IsDefiningFunction M ϱ) (h : ℝ) (hh : 0 < h)
    (νh νv κh κv α : ℝ) (hνh : 0 < νh) (hνv : 0 < νv) (hκh : 0 < κh) (hκv : 0 < κv)
    (hα : 0 < α) (f₀ β : ℝ) (Q : Layer3 → ℝ)
    (hQ : ∃ dQ : Fin 3 → Layer3 → ℝ, IsH1 (layerDomain M h) Q dQ)
    (a : PrimitiveInitialData) (ha : IsAdmissibleInitialData M ϱ h a)
    (tf : ℝ) (htf : 0 < tf) :
    (∃ V₁ V₂ Θ : LayerField,
      IsPrimitiveStrongSolution M ϱ h νh νv κh κv α f₀ β Q a tf V₁ V₂ Θ) ∧
    (∀ V₁ V₂ Θ V₁' V₂' Θ' : LayerField,
      IsPrimitiveStrongSolution M ϱ h νh νv κh κv α f₀ β Q a tf V₁ V₂ Θ →
      IsPrimitiveStrongSolution M ϱ h νh νv κh κv α f₀ β Q a tf V₁' V₂' Θ' →
      ∀ t ∈ Icc 0 tf,
        V₁.val t =ᵐ[volume.restrict (layerDomain M h)] V₁'.val t ∧
        V₂.val t =ᵐ[volume.restrict (layerDomain M h)] V₂'.val t ∧
        Θ.val t =ᵐ[volume.restrict (layerDomain M h)] Θ'.val t) ∧
    (∀ (an : ℕ → PrimitiveInitialData) (V₁n V₂n Θn : ℕ → LayerField)
        (V₁ V₂ Θ : LayerField),
      (∀ n, IsAdmissibleInitialData M ϱ h (an n)) →
      Tendsto (fun n => initialDataDistSq (layerDomain M h) (an n) a) atTop (𝓝 0) →
      (∀ n, IsPrimitiveStrongSolution M ϱ h νh νv κh κv α f₀ β Q (an n) tf
        (V₁n n) (V₂n n) (Θn n)) →
      IsPrimitiveStrongSolution M ϱ h νh νv κh κv α f₀ β Q a tf V₁ V₂ Θ →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 tf,
        ∫ X in layerDomain M h, (((V₁n n).val t X - V₁.val t X) ^ 2 +
          ((V₂n n).val t X - V₂.val t X) ^ 2 + ((Θn n).val t X - Θ.val t X) ^ 2) < ε)

end

end WantedExt.EarthScience.NonlinearGFDStabilityPrimitiveEqsWanted
