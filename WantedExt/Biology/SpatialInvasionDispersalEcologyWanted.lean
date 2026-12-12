/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.PlanarShooting.LogisticProfile
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Spatial invasion and dispersal ecology

Formal target statements for seven theorems on reaction–diffusion models of spatial ecology and
population genetics:

1. **Skellam–Kierstead–Slobodkin critical patch size (1951, 1953):** on a bounded connected `C²`
   habitat with hostile (Dirichlet) boundary, the diffusive logistic equation
   `∂ₜu = D Δu + r u (1 - u / K)` drives every solution to `0` when `r / D ≤ λ₁`, the principal
   Dirichlet eigenvalue of `-Δ`, and otherwise has a unique positive steady state attracting every
   nontrivial nonnegative solution; on `(0, L)`, `λ₁ = (π / L)²`, so persistence holds exactly
   when `L > π √(D / r)`.
2. **Dockery–Hutson–Mischaikow–Pernarowski evolution of slow dispersal (1998):** two competitors
   that differ only in their diffusion rates `d₁ < d₂` in a non-constant environment `m` with
   `∫ m > 0` and zero-flux boundary: the slower diffuser drives the faster one to extinction, and
   the principal Neumann eigenvalue of `-d Δ - m` is strictly increasing in `d`.
3. **Speirs–Gurney and Pachepsky–Lutscher–Nisbet–Lewis drift paradox (2001, 2005):** a logistic
   population in a river of length `L` with diffusion `D`, drift `v > 0`, a zero-flux upstream end
   and a hostile downstream end persists exactly when `v < 2 √(r D)` and `L` exceeds
   `L_c = 2 D / √(4 r D - v²) · (π - arctan (√(4 r D - v²) / v))`.
4. **Shigesada–Kawasaki–Teramoto cross-diffusion and the Lou–Ni theorems (1979, 1996):** for the
   SKT competition system with weak competition on an interval with zero-flux boundary, weak
   self- and cross-diffusion relative to diffusion allow only the constant coexistence steady
   state, while a large cross-diffusion pressure `ρ₁₂` creates non-constant positive steady states.
5. **Bramson's logarithmic correction (1978, 1983):** for `∂ₜu = ∂ₓₓu + u (1 - u)` with initial
   data vanishing on a right half-line and positive at `-∞`, the front sits at
   `2 t - (3 / 2) log t + C + o(1)` and the solution converges to the minimal-speed front in
   that frame, uniformly in space.
6. **Fife–McLeod stability of bistable fronts (1977):** for a bistable `f`, the front of
   `∂ₜu = ∂ₓₓu + f(u)` is unique up to translation, its speed has the sign of `∫₀¹ f`, and it
   attracts every initial datum lying above the middle zero `α` near `-∞` and below `α` near
   `+∞`, exponentially fast and up to a shift.
7. **Aronson–Weinberger hair-trigger effect and spreading speed (1975, 1978):** for
   `∂ₜu = Δu + f(u)` on `ℝᵈ`, every nontrivial perturbation of `0` invades when `f > 0` on
   `(0, 1)` and `f(s) ≥ κ s^(1 + 2 / d)` near `0`, and compactly supported disturbances spread with
   the minimal one-dimensional front speed `c*`, in the monostable case and, for data large on a
   large ball, in the bistable case with `∫₀¹ f > 0`.

Bounded domains of class `C²` are described by local defining functions (`IsBoundedC2Domain`)
and the zero-flux condition by the normal component of the gradient (`HasZeroNormalDerivative`).
Principal eigenvalues are defined by the Rayleigh principle. Each theorem about an evolution
problem asserts that a solution in the stated class exists and describes every such solution.

Sources:
- J. G. Skellam, *Random dispersal in theoretical populations*, Biometrika 38 (1951), 196–218.
- H. Kierstead and L. B. Slobodkin, *The size of water masses containing plankton blooms*,
  J. Mar. Res. 12 (1953), 141–147.
- R. S. Cantrell and C. Cosner, *Spatial Ecology via Reaction-Diffusion Equations*, Wiley,
  Chichester, 2003, Chapters 3 and 5.
- J. Dockery, V. Hutson, K. Mischaikow and M. Pernarowski, *The evolution of slow dispersal rates:
  a reaction diffusion model*, J. Math. Biol. 37 (1998), 61–83.
- D. C. Speirs and W. S. C. Gurney, *Population persistence in rivers and estuaries*, Ecology 82
  (2001), 1219–1237.
- E. Pachepsky, F. Lutscher, R. M. Nisbet and M. A. Lewis, *Persistence, spread and the drift
  paradox*, Theor. Popul. Biol. 67 (2005), 61–73.
- N. Shigesada, K. Kawasaki and E. Teramoto, *Spatial segregation of interacting species*,
  J. Theor. Biol. 79 (1979), 83–99.
- Y. Lou and W.-M. Ni, *Diffusion, self-diffusion and cross-diffusion*, J. Differential Equations
  131 (1996), 79–131.
- M. Bramson, *Maximal displacement of branching Brownian motion*, Comm. Pure Appl. Math. 31
  (1978), 531–581.
- M. Bramson, *Convergence of solutions of the Kolmogorov equation to travelling waves*, Mem.
  Amer. Math. Soc. 44 (1983), no. 285.
- P. C. Fife and J. B. McLeod, *The approach of solutions of nonlinear diffusion equations to
  travelling front solutions*, Arch. Ration. Mech. Anal. 65 (1977), 335–361.
- D. G. Aronson and H. F. Weinberger, *Nonlinear diffusion in population genetics, combustion,
  and nerve pulse propagation*, in *Partial Differential Equations and Related Topics*, Lecture
  Notes in Math. 446, Springer, Berlin, 1975, 5–49.
- D. G. Aronson and H. F. Weinberger, *Multidimensional nonlinear diffusion arising in population
  genetics*, Adv. Math. 30 (1978), 33–76.
-/

@[expose] public section

open Filter MeasureTheory Topology

namespace WantedExt.Biology.SpatialInvasionDispersalEcologyWanted

/-! ## Bounded `C²` domains and the zero-flux boundary condition -/

/-- `ψ` is a local defining function of class `C²` for `Ω` at the point `p`: `ψ` is `C²`, its
gradient at `p` is nonzero, and on some neighborhood `U` of `p` the set `Ω` is the sublevel set
`{x | ψ x < 0}`. When `p ∈ frontier Ω`, `gradient ψ p` is then an outward normal to `Ω` at `p`. -/
def IsLocalDefiningFunction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : Set E) (p : E) (ψ : E → ℝ) : Prop :=
  ContDiff ℝ 2 ψ ∧ gradient ψ p ≠ 0 ∧ ∃ U ∈ 𝓝 p, Ω ∩ U = {x | ψ x < 0} ∩ U

/-- `Ω` is a bounded domain of class `C²`: a bounded connected open set with a local defining
function of class `C²` (`IsLocalDefiningFunction`) at each of its boundary points. -/
def IsBoundedC2Domain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : Set E) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
    ∀ p ∈ frontier Ω, ∃ ψ : E → ℝ, IsLocalDefiningFunction Ω p ψ

/-- The homogeneous Neumann (zero-flux) boundary condition `∂w/∂ν = 0` on the boundary of `Ω`,
for `w` differentiable in `Ω`: at every boundary point `p` and for every local defining function
`ψ` of `Ω` at `p`, the normal component `⟪∇w(x), ∇ψ(p)⟫` tends to `0` as `x → p` within `Ω`. -/
def HasZeroNormalDerivative {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : Set E) (w : E → ℝ) : Prop :=
  ∀ p ∈ frontier Ω, ∀ ψ : E → ℝ, IsLocalDefiningFunction Ω p ψ →
    Tendsto (fun x => inner ℝ (gradient w x) (gradient ψ p)) (𝓝[Ω] p) (𝓝 0)

/-! ## Skellam and Kierstead–Slobodkin critical patch size -/

/-- The principal Dirichlet eigenvalue `λ₁(Ω)` of `-Δ` on an open set `Ω`, by the Rayleigh
principle: the infimum of `(∫ ‖∇φ‖²) / (∫ φ²)` over the nonzero `C¹` functions `φ` with compact
support contained in `Ω`. -/
noncomputable def dirichletPrincipalEigenvalue {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Set E) : ℝ :=
  sInf {q : ℝ | ∃ φ : E → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧ φ ≠ 0 ∧
    q = (∫ x, ‖gradient φ x‖ ^ 2) / ∫ x, φ x ^ 2}

/-- A classical solution of the diffusive logistic equation with hostile boundary,
`∂ₜu = D Δu + r u (1 - u / K)` in `Ω`, `u = 0` on the boundary of `Ω`, `u(0, ·) = u₀`: `u` is
continuous on `[0, ∞) × closure Ω`, equals `u₀` at time `0` and `0` on `frontier Ω`, and for
`t > 0` and `x ∈ Ω` it is `C²` in space near `x` with time derivative
`D Δu + r u (1 - u / K)` at `(t, x)`. -/
structure IsDirichletLogisticSolution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : Set E) (D r K : ℝ) (u₀ : E → ℝ) (u : ℝ → E → ℝ) : Prop where
  continuousOn : ContinuousOn (Function.uncurry u) (Set.Ici (0 : ℝ) ×ˢ closure Ω)
  initial : ∀ x ∈ closure Ω, u 0 x = u₀ x
  boundary : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ frontier Ω, u t x = 0
  contDiffAt : ∀ t : ℝ, 0 < t → ∀ x ∈ Ω, ContDiffAt ℝ 2 (u t) x
  equation : ∀ t : ℝ, 0 < t → ∀ x ∈ Ω,
    HasDerivAt (fun s => u s x)
      (D * Laplacian.laplacian (u t) x + r * u t x * (1 - u t x / K)) t

/-- A positive classical steady state of the diffusive logistic equation with hostile boundary:
`w` is continuous on `closure Ω`, vanishes on `frontier Ω`, is positive and `C²` in `Ω`, and
satisfies `D Δw + r w (1 - w / K) = 0` in `Ω`. -/
structure IsDirichletLogisticSteadyState {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E) (D r K : ℝ) (w : E → ℝ) :
    Prop where
  continuousOn : ContinuousOn w (closure Ω)
  boundary : ∀ x ∈ frontier Ω, w x = 0
  pos : ∀ x ∈ Ω, 0 < w x
  contDiffAt : ∀ x ∈ Ω, ContDiffAt ℝ 2 w x
  equation : ∀ x ∈ Ω, D * Laplacian.laplacian w x + r * w x * (1 - w x / K) = 0

/-- **Skellam–Kierstead–Slobodkin critical patch theorem** (Skellam 1951; Kierstead and
Slobodkin 1953; Cantrell and Cosner 2003, Chapter 3). Let `Ω` be a bounded `C²` domain in a
finite-dimensional real inner product space, let `D, r, K > 0`, write
`λ₁ = dirichletPrincipalEigenvalue Ω`, and let `u₀` be continuous and nonnegative on
`closure Ω`, zero on `frontier Ω`, and not identically zero in `Ω`. Then:

1. (well-posedness) the diffusive logistic equation with hostile boundary and initial value `u₀`
   has a classical solution (`IsDirichletLogisticSolution`);
2. (persistence criterion) a positive steady state (`IsDirichletLogisticSteadyState`) exists if
   and only if `λ₁ < r / D`;
3. (extinction) if `r / D ≤ λ₁`, every solution with initial value `u₀` tends to `0` uniformly
   on `closure Ω`;
4. (persistence) if `λ₁ < r / D`, there is a positive steady state `u*`, every positive steady
   state agrees with `u*` on `closure Ω`, and every solution with initial value `u₀` tends to
   `u*` uniformly on `closure Ω`. -/
theorem_wanted skellam_critical_patch_dichotomy {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Set E) (hΩ : IsBoundedC2Domain Ω) (D r K : ℝ) (hD : 0 < D) (hr : 0 < r) (hK : 0 < K)
    (u₀ : E → ℝ) (hu₀ : ContinuousOn u₀ (closure Ω)) (hu₀_nonneg : ∀ x ∈ closure Ω, 0 ≤ u₀ x)
    (hu₀_bdry : ∀ x ∈ frontier Ω, u₀ x = 0) (hu₀_ne : ∃ x ∈ Ω, u₀ x ≠ 0) :
    (∃ u, IsDirichletLogisticSolution Ω D r K u₀ u) ∧
    ((∃ w, IsDirichletLogisticSteadyState Ω D r K w) ↔
      dirichletPrincipalEigenvalue Ω < r / D) ∧
    (r / D ≤ dirichletPrincipalEigenvalue Ω →
      ∀ u, IsDirichletLogisticSolution Ω D r K u₀ u →
        TendstoUniformlyOn u (fun _ => 0) atTop (closure Ω)) ∧
    (dirichletPrincipalEigenvalue Ω < r / D →
      ∃ uStar, IsDirichletLogisticSteadyState Ω D r K uStar ∧
        (∀ w, IsDirichletLogisticSteadyState Ω D r K w → Set.EqOn w uStar (closure Ω)) ∧
        ∀ u, IsDirichletLogisticSolution Ω D r K u₀ u →
          TendstoUniformlyOn u uStar atTop (closure Ω))

/-- **Critical patch length on an interval** (Skellam 1951; Kierstead and Slobodkin 1953). For
`L > 0`, the interval `(0, L)` of `ℝ` is a bounded `C²` domain whose principal Dirichlet
eigenvalue is `(π / L) ^ 2`; hence, for `D, r > 0`, the persistence criterion `λ₁ < r / D` of
`skellam_critical_patch_dichotomy` holds exactly when `L` exceeds the critical patch length
`π √(D / r)`. -/
theorem_wanted skellam_critical_patch_length (L D r : ℝ) (hL : 0 < L) (hD : 0 < D) (hr : 0 < r) :
    IsBoundedC2Domain (Set.Ioo (0 : ℝ) L) ∧
    dirichletPrincipalEigenvalue (Set.Ioo (0 : ℝ) L) = (Real.pi / L) ^ 2 ∧
    (dirichletPrincipalEigenvalue (Set.Ioo (0 : ℝ) L) < r / D ↔
      Real.pi * Real.sqrt (D / r) < L)

/-! ## Dockery–Hutson–Mischaikow–Pernarowski evolution of slow dispersal -/

/-- The principal eigenvalue `σ₁(d, m)` of `-d Δ - m` on `Ω` with homogeneous Neumann boundary
condition, by the Rayleigh principle: the infimum of
`(d ∫_Ω ‖∇φ‖² - ∫_Ω m φ²) / ∫_Ω φ²` over the `C¹` functions `φ` on the whole space with
`∫_Ω φ² ≠ 0`. -/
noncomputable def neumannPrincipalEigenvalue {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Set E) (d : ℝ) (m : E → ℝ) : ℝ :=
  sInf {q : ℝ | ∃ φ : E → ℝ, ContDiff ℝ 1 φ ∧ (∫ x in Ω, φ x ^ 2) ≠ 0 ∧
    q = (d * (∫ x in Ω, ‖gradient φ x‖ ^ 2) - ∫ x in Ω, m x * φ x ^ 2) /
      ∫ x in Ω, φ x ^ 2}

/-- A positive classical steady state of the diffusive logistic equation
`d Δw + w (m - w) = 0` in `Ω` with zero-flux boundary: `w` is continuous and positive on
`closure Ω`, `C²` in `Ω`, solves the equation in `Ω`, and satisfies
`HasZeroNormalDerivative Ω w`. -/
structure IsNeumannLogisticSteadyState {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : Set E) (d : ℝ) (m w : E → ℝ) : Prop where
  continuousOn : ContinuousOn w (closure Ω)
  pos : ∀ x ∈ closure Ω, 0 < w x
  contDiffAt : ∀ x ∈ Ω, ContDiffAt ℝ 2 w x
  equation : ∀ x ∈ Ω, d * Laplacian.laplacian w x + w x * (m x - w x) = 0
  neumann : HasZeroNormalDerivative Ω w

/-- A classical solution of the competition system of two phenotypes differing only in their
diffusion rates, `∂ₜu = d₁ Δu + u (m - u - v)` and `∂ₜv = d₂ Δv + v (m - u - v)` in `Ω` with
zero-flux boundary and initial values `u₀`, `v₀`: `u` and `v` are continuous on
`[0, ∞) × closure Ω` and equal `u₀`, `v₀` at time `0` on `closure Ω`; for `t > 0` they are `C²` in
space near every point of `Ω`, have the stated time derivatives there, and satisfy the zero-flux
condition `HasZeroNormalDerivative`. -/
structure IsSlowFastCompetitionSolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E) (d₁ d₂ : ℝ) (m u₀ v₀ : E → ℝ)
    (u v : ℝ → E → ℝ) : Prop where
  continuousOn_u : ContinuousOn (Function.uncurry u) (Set.Ici (0 : ℝ) ×ˢ closure Ω)
  continuousOn_v : ContinuousOn (Function.uncurry v) (Set.Ici (0 : ℝ) ×ˢ closure Ω)
  initial : ∀ x ∈ closure Ω, u 0 x = u₀ x ∧ v 0 x = v₀ x
  contDiffAt : ∀ t : ℝ, 0 < t → ∀ x ∈ Ω, ContDiffAt ℝ 2 (u t) x ∧ ContDiffAt ℝ 2 (v t) x
  equation_u : ∀ t : ℝ, 0 < t → ∀ x ∈ Ω,
    HasDerivAt (fun s => u s x)
      (d₁ * Laplacian.laplacian (u t) x + u t x * (m x - u t x - v t x)) t
  equation_v : ∀ t : ℝ, 0 < t → ∀ x ∈ Ω,
    HasDerivAt (fun s => v s x)
      (d₂ * Laplacian.laplacian (v t) x + v t x * (m x - u t x - v t x)) t
  neumann : ∀ t : ℝ, 0 < t → HasZeroNormalDerivative Ω (u t) ∧ HasZeroNormalDerivative Ω (v t)

/-- **Evolution of slow dispersal** (Dockery, Hutson, Mischaikow and Pernarowski 1998; Cantrell
and Cosner 2003, Chapter 5). Let `Ω` be a bounded `C²` domain in a finite-dimensional real inner
product space, let `m` be `C²`, non-constant on `Ω`, with `∫_Ω m > 0`, and let
`0 < d₁ < d₂`. Then:

1. (monotone principal eigenvalue) `d ↦ neumannPrincipalEigenvalue Ω d m`, the principal
   Neumann eigenvalue of `-d Δ - m`, is strictly increasing on `(0, ∞)`;
2. (the slower diffuser wins) there is a positive steady state `u*` of
   `d₁ Δw + w (m - w) = 0` with zero-flux boundary (`IsNeumannLogisticSteadyState`) such that for
   all initial values `u₀, v₀` continuous and nonnegative on `closure Ω` with `u₀` not identically
   zero in `Ω`, the competition system (`IsSlowFastCompetitionSolution`) has a classical
   solution, and every solution satisfies `u → u*` and `v → 0` uniformly on `closure Ω`. -/
theorem_wanted dockery_slow_dispersal_wins {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Set E) (hΩ : IsBoundedC2Domain Ω) (m : E → ℝ) (hm : ContDiff ℝ 2 m)
    (hm_nonconst : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y) (hm_int : 0 < ∫ x in Ω, m x)
    (d₁ d₂ : ℝ) (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) :
    StrictMonoOn (fun d => neumannPrincipalEigenvalue Ω d m) (Set.Ioi 0) ∧
    ∃ uStar, IsNeumannLogisticSteadyState Ω d₁ m uStar ∧
      ∀ u₀ v₀ : E → ℝ, ContinuousOn u₀ (closure Ω) → ContinuousOn v₀ (closure Ω) →
        (∀ x ∈ closure Ω, 0 ≤ u₀ x) → (∀ x ∈ closure Ω, 0 ≤ v₀ x) → (∃ x ∈ Ω, u₀ x ≠ 0) →
        (∃ u v, IsSlowFastCompetitionSolution Ω d₁ d₂ m u₀ v₀ u v) ∧
        ∀ u v, IsSlowFastCompetitionSolution Ω d₁ d₂ m u₀ v₀ u v →
          TendstoUniformlyOn u uStar atTop (closure Ω) ∧
          TendstoUniformlyOn v (fun _ => 0) atTop (closure Ω)

/-! ## The drift paradox: critical river length -/

/-- The critical river length
`L_c = 2 D / √(4 r D - v²) · (π - arctan (√(4 r D - v²) / v))` of Speirs and Gurney (2001) for
diffusion `D`, downstream drift speed `v` and growth rate `r`; it is meaningful for
`0 < v < 2 √(r D)`. -/
noncomputable def criticalRiverLength (D v r : ℝ) : ℝ :=
  2 * D / Real.sqrt (4 * r * D - v ^ 2) *
    (Real.pi - Real.arctan (Real.sqrt (4 * r * D - v ^ 2) / v))

/-- A classical solution of the logistic advection–diffusion equation in a river `[0, L]`,
`∂ₜu = D ∂ₓₓu - v ∂ₓu + r u (1 - u / K)`, with zero-flux upstream end `D ∂ₓu - v u = 0` at
`x = 0`, hostile downstream end `u = 0` at `x = L`, and initial value `u₀`: `u` is continuous on
`[0, ∞) × [0, L]` and equals `u₀` at time `0`; for `t > 0`, `u t` is twice differentiable on
`(0, L)` with the stated time derivative there, has a right derivative `a` at `0` with
`D a - v u(t, 0) = 0`, and `u(t, L) = 0` for `t ≥ 0`. -/
structure IsRiverSolution (L D v r K : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn (Function.uncurry u) (Set.Ici (0 : ℝ) ×ˢ Set.Icc 0 L)
  initial : ∀ x ∈ Set.Icc 0 L, u 0 x = u₀ x
  space : ∀ t : ℝ, 0 < t → ∀ x ∈ Set.Ioo 0 L,
    HasDerivAt (u t) (deriv (u t) x) x ∧ HasDerivAt (deriv (u t)) (deriv (deriv (u t)) x) x
  equation : ∀ t : ℝ, 0 < t → ∀ x ∈ Set.Ioo 0 L,
    HasDerivAt (fun s => u s x)
      (D * deriv (deriv (u t)) x - v * deriv (u t) x + r * u t x * (1 - u t x / K)) t
  upstream : ∀ t : ℝ, 0 < t →
    ∃ a : ℝ, HasDerivWithinAt (u t) a (Set.Icc 0 L) 0 ∧ D * a - v * u t 0 = 0
  downstream : ∀ t : ℝ, 0 ≤ t → u t L = 0

/-- A positive classical steady state of the logistic advection–diffusion equation in the river
`[0, L]`: `w` is continuous on `[0, L]`, positive on `[0, L)`, twice differentiable on `(0, L)`
with `D w'' - v w' + r w (1 - w / K) = 0` there, has a right derivative `a` at `0` with
`D a - v w(0) = 0`, and `w(L) = 0`. -/
structure IsRiverSteadyState (L D v r K : ℝ) (w : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn w (Set.Icc 0 L)
  pos : ∀ x ∈ Set.Ico 0 L, 0 < w x
  space : ∀ x ∈ Set.Ioo 0 L,
    HasDerivAt w (deriv w x) x ∧ HasDerivAt (deriv w) (deriv (deriv w) x) x
  equation : ∀ x ∈ Set.Ioo 0 L,
    D * deriv (deriv w) x - v * deriv w x + r * w x * (1 - w x / K) = 0
  upstream : ∃ a : ℝ, HasDerivWithinAt w a (Set.Icc 0 L) 0 ∧ D * a - v * w 0 = 0
  downstream : w L = 0

/-- **Drift paradox and critical river length** (Speirs and Gurney 2001; Pachepsky, Lutscher,
Nisbet and Lewis 2005; the logistic dichotomy as in Cantrell and Cosner 2003, Chapter 3). Let
`L, D, v, r, K > 0` and let `u₀` be continuous and nonnegative on `[0, L]` with `u₀(L) = 0` and
`u₀` not identically zero. Say that the population persists when `v < 2 √(r D)` and
`criticalRiverLength D v r < L`. Then:

1. (well-posedness) the river problem with initial value `u₀` has a classical solution
   (`IsRiverSolution`);
2. (persistence criterion) a positive steady state (`IsRiverSteadyState`) exists if and only if
   the population persists; in particular a drift `v ≥ 2 √(r D)` washes the population out of
   every river, whatever its length;
3. (washout) if the population does not persist, every solution with initial value `u₀` tends to
   `0` uniformly on `[0, L]`;
4. (persistence) if the population persists, there is a positive steady state `w`, every
   positive steady state agrees with `w` on `[0, L]`, and every solution with initial value `u₀`
   tends to `w` uniformly on `[0, L]`. -/
theorem_wanted drift_paradox_critical_river_length (L D v r K : ℝ) (hL : 0 < L) (hD : 0 < D)
    (hv : 0 < v) (hr : 0 < r) (hK : 0 < K) (u₀ : ℝ → ℝ) (hu₀ : ContinuousOn u₀ (Set.Icc 0 L))
    (hu₀_nonneg : ∀ x ∈ Set.Icc 0 L, 0 ≤ u₀ x) (hu₀_L : u₀ L = 0)
    (hu₀_ne : ∃ x ∈ Set.Icc 0 L, u₀ x ≠ 0) :
    let persists : Prop := v < 2 * Real.sqrt (r * D) ∧ criticalRiverLength D v r < L
    (∃ u, IsRiverSolution L D v r K u₀ u) ∧
    ((∃ w, IsRiverSteadyState L D v r K w) ↔ persists) ∧
    (¬ persists → ∀ u, IsRiverSolution L D v r K u₀ u →
      TendstoUniformlyOn u (fun _ => 0) atTop (Set.Icc 0 L)) ∧
    (persists → ∃ w, IsRiverSteadyState L D v r K w ∧
      (∀ w', IsRiverSteadyState L D v r K w' → Set.EqOn w' w (Set.Icc 0 L)) ∧
      ∀ u, IsRiverSolution L D v r K u₀ u → TendstoUniformlyOn u w atTop (Set.Icc 0 L))

/-! ## Shigesada–Kawasaki–Teramoto cross-diffusion: the Lou–Ni theorems -/

/-- A positive classical steady state of the Shigesada–Kawasaki–Teramoto competition system on
the interval `[0, L]` with zero-flux boundary:
`((d₁ + ρ₁₁ u + ρ₁₂ v) u)'' + u (a₁ - b₁ u - c₁ v) = 0` and
`((d₂ + ρ₂₁ u + ρ₂₂ v) v)'' + v (a₂ - b₂ u - c₂ v) = 0` on `(0, L)`, where `u` and `v` are `C²`
and positive on `[0, L]` and have zero one-sided derivatives at `0` and `L`. -/
structure IsSKTSteadyState (L d₁ d₂ ρ₁₁ ρ₁₂ ρ₂₁ ρ₂₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (u v : ℝ → ℝ) :
    Prop where
  contDiffOn : ContDiffOn ℝ 2 u (Set.Icc 0 L) ∧ ContDiffOn ℝ 2 v (Set.Icc 0 L)
  pos : ∀ x ∈ Set.Icc 0 L, 0 < u x ∧ 0 < v x
  neumann : HasDerivWithinAt u 0 (Set.Icc 0 L) 0 ∧ HasDerivWithinAt u 0 (Set.Icc 0 L) L ∧
    HasDerivWithinAt v 0 (Set.Icc 0 L) 0 ∧ HasDerivWithinAt v 0 (Set.Icc 0 L) L
  equation : ∀ x ∈ Set.Ioo 0 L,
    deriv (deriv (fun y => (d₁ + ρ₁₁ * u y + ρ₁₂ * v y) * u y)) x +
        u x * (a₁ - b₁ * u x - c₁ * v x) = 0 ∧
      deriv (deriv (fun y => (d₂ + ρ₂₁ * u y + ρ₂₂ * v y) * v y)) x +
        v x * (a₂ - b₂ * u x - c₂ * v x) = 0

/-- **Lou–Ni theorems for the SKT cross-diffusion system** (Shigesada, Kawasaki and Teramoto
1979; Lou and Ni 1996, Theorems 1.2 and 1.3, via Theorem 5.9). Consider the steady states
(`IsSKTSteadyState`) on an interval `[0, L]`, `L > 0`, with positive reaction coefficients
`aᵢ, bᵢ, cᵢ` in the weak competition case `c₁ / c₂ < a₁ / a₂ < b₁ / b₂`, and let
`u* = (a₁ c₂ - a₂ c₁) / (b₁ c₂ - b₂ c₁)` and `v* = (b₁ a₂ - b₂ a₁) / (b₁ c₂ - b₂ c₁)`. Then:

1. `u* > 0` and `v* > 0`;
2. (weak self- and cross-diffusion: Theorem 1.2(i)) there is `C₃ > 0` such that for all
   `d₁, d₂ > 0` and `ρᵢⱼ ≥ 0` with `ρ₁₁ / d₁, ρ₁₂ / d₁, ρ₂₁ / d₂, ρ₂₂ / d₂ ≤ C₃`, every steady
   state equals `(u*, v*)` on `[0, L]`; in particular this holds without self- and
   cross-diffusion (`ρᵢⱼ = 0`);
3. (strong cross-diffusion creates patterns: Theorem 1.3(i)) if
   `a₁ / a₂ > (b₁ / b₂ + c₁ / c₂) / 2`, then for every odd `k ≥ 1` and all `d₁, d₂ > 0` and
   `ρ₁₁, ρ₂₁, ρ₂₂ ≥ 0` with
   `(b₂ u* - c₂ v*) / ((k + 1) π / L)² < d₂ + 2 v* ρ₂₂ < (b₂ u* - c₂ v*) / (k π / L)²`, there is
   `Λ` such that for every `ρ₁₂ ≥ Λ` there is a steady state `(u, v)` that is not constant on
   `[0, L]`.

On an interval the nonzero Neumann eigenvalues `(k π / L)²`, `k ≥ 1`, are all simple, so the
parity hypothesis of Lou and Ni (Theorem 5.9: the multiplicities of the first `k` nonzero
eigenvalues add up to an odd number) says exactly that `k` is odd. -/
theorem_wanted lou_ni_cross_diffusion_steady_states (L a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (hL : 0 < L)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hweak₁ : c₁ / c₂ < a₁ / a₂) (hweak₂ : a₁ / a₂ < b₁ / b₂) :
    let uStar := (a₁ * c₂ - a₂ * c₁) / (b₁ * c₂ - b₂ * c₁)
    let vStar := (b₁ * a₂ - b₂ * a₁) / (b₁ * c₂ - b₂ * c₁)
    0 < uStar ∧ 0 < vStar ∧
    (∃ C₃ : ℝ, 0 < C₃ ∧ ∀ d₁ d₂ ρ₁₁ ρ₁₂ ρ₂₁ ρ₂₂ : ℝ, 0 < d₁ → 0 < d₂ →
      0 ≤ ρ₁₁ → 0 ≤ ρ₁₂ → 0 ≤ ρ₂₁ → 0 ≤ ρ₂₂ →
      ρ₁₁ / d₁ ≤ C₃ → ρ₁₂ / d₁ ≤ C₃ → ρ₂₁ / d₂ ≤ C₃ → ρ₂₂ / d₂ ≤ C₃ →
      ∀ u v : ℝ → ℝ, IsSKTSteadyState L d₁ d₂ ρ₁₁ ρ₁₂ ρ₂₁ ρ₂₂ a₁ a₂ b₁ b₂ c₁ c₂ u v →
        ∀ x ∈ Set.Icc 0 L, u x = uStar ∧ v x = vStar) ∧
    ((b₁ / b₂ + c₁ / c₂) / 2 < a₁ / a₂ →
      ∀ k : ℕ, Odd k → ∀ d₁ d₂ ρ₁₁ ρ₂₁ ρ₂₂ : ℝ, 0 < d₁ → 0 < d₂ →
        0 ≤ ρ₁₁ → 0 ≤ ρ₂₁ → 0 ≤ ρ₂₂ →
        (b₂ * uStar - c₂ * vStar) / (((k : ℝ) + 1) * Real.pi / L) ^ 2 <
          d₂ + 2 * vStar * ρ₂₂ →
        d₂ + 2 * vStar * ρ₂₂ < (b₂ * uStar - c₂ * vStar) / ((k : ℝ) * Real.pi / L) ^ 2 →
        ∃ Λ : ℝ, ∀ ρ₁₂ : ℝ, Λ ≤ ρ₁₂ →
          ∃ u v : ℝ → ℝ, IsSKTSteadyState L d₁ d₂ ρ₁₁ ρ₁₂ ρ₂₁ ρ₂₂ a₁ a₂ b₁ b₂ c₁ c₂ u v ∧
            ¬ ∀ x ∈ Set.Icc 0 L, u x = u 0 ∧ v x = v 0)

/-! ## The Cauchy problem `∂ₜu = Δu + f(u)` and traveling fronts -/

/-- A solution of the Cauchy problem for `∂ₜu = Δu + f(u)` on the whole space `E`, with values in
`[0, 1]` and initial value `u₀` attained in `L¹_loc`: for `t > 0`, `u t` takes values in `[0, 1]`
and is `C²`, `u` is jointly continuous on `(0, ∞) × E`, the time derivative at `(t, x)` is
`Δ(u t)(x) + f(u(t, x))`, and `∫_{‖x‖ ≤ R} |u(t, x) - u₀(x)| dx → 0` as `t → 0⁺` for every `R`. -/
structure IsReactionDiffusionSolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : ℝ → ℝ) (u₀ : E → ℝ) (u : ℝ → E → ℝ) : Prop where
  mem_Icc : ∀ t : ℝ, 0 < t → ∀ x : E, u t x ∈ Set.Icc (0 : ℝ) 1
  continuousOn : ContinuousOn (Function.uncurry u) (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E))
  contDiff : ∀ t : ℝ, 0 < t → ContDiff ℝ 2 (u t)
  equation : ∀ t : ℝ, 0 < t → ∀ x : E,
    HasDerivAt (fun s => u s x) (Laplacian.laplacian (u t) x + f (u t x)) t
  initial_trace : ∀ R : ℝ,
    Tendsto (fun t => ∫ x in Metric.closedBall (0 : E) R, |u t x - u₀ x|) (𝓝[>] 0) (𝓝 0)

/-- A traveling front of speed `c` for `∂ₜu = ∂ₓₓu + f(u)` joining `1` to `0`: a profile `U` with
values in `[0, 1]`, twice differentiable with derivative `U'` and `U'' = -c U' - f(U)` (so that
`u(t, x) = U(x - c t)` solves the equation), with `U → 1` at `-∞` and `U → 0` at `+∞`. -/
def IsTravelingFront (f : ℝ → ℝ) (c : ℝ) (U U' : ℝ → ℝ) : Prop :=
  (∀ z, HasDerivAt U (U' z) z ∧ HasDerivAt U' (-(c * U' z) - f (U z)) z) ∧
    (∀ z, U z ∈ Set.Icc (0 : ℝ) 1) ∧ Tendsto U atBot (𝓝 1) ∧ Tendsto U atTop (𝓝 0)

/-- The minimal front speed `c*` of `∂ₜu = ∂ₓₓu + f(u)`: the infimum of the speeds `c` of the
traveling fronts (`IsTravelingFront`) joining `1` to `0`. -/
noncomputable def minimalFrontSpeed (f : ℝ → ℝ) : ℝ :=
  sInf {c : ℝ | ∃ U U' : ℝ → ℝ, IsTravelingFront f c U U'}

/-! ## Bramson's logarithmic correction for the Fisher–KPP equation -/

/-- **Bramson's logarithmic correction for the Fisher–KPP equation** (Bramson 1978, 1983).
Consider `∂ₜu = ∂ₓₓu + u (1 - u)` on `ℝ`, whose minimal front speed is `2`. Let `u₀` be measurable
with values in `[0, 1]`, vanishing on a right half-line `[x₁, ∞)` and bounded below by some
`δ > 0` on a left half-line `(-∞, x₂]`; the Heaviside datum `1_{x ≤ 0}` is an example. Then a
solution (`IsReactionDiffusionSolution`) with initial value `u₀` exists, and for every solution
`u` and every traveling front `U` of speed `2` (`IsFront 1 1 2 U U'`: `U'' + 2 U' + U (1 - U) = 0`,
`0 < U < 1`, `U → 1` at `-∞`, `U → 0` at `+∞`) there are constants `C` and `m₀` such that

1. `u(t, x + 2 t - (3 / 2) log t) → U(x - C)` uniformly in `x ∈ ℝ` as `t → ∞`;
2. the median front position `m(t) = sup {x | u(t, x) ≥ 1 / 2}` satisfies
   `m(t) = 2 t - (3 / 2) log t + m₀ + o(1)` as `t → ∞`. -/
theorem_wanted bramson_logarithmic_correction (u₀ : ℝ → ℝ) (hu₀ : Measurable u₀)
    (hu₀_mem : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) (hu₀_right : ∃ x₁ : ℝ, ∀ x, x₁ ≤ x → u₀ x = 0)
    (hu₀_left : ∃ x₂ δ : ℝ, 0 < δ ∧ ∀ x, x ≤ x₂ → δ ≤ u₀ x) :
    (∃ u, IsReactionDiffusionSolution (fun s => s * (1 - s)) u₀ u) ∧
    ∀ u, IsReactionDiffusionSolution (fun s => s * (1 - s)) u₀ u →
      ∀ U U' : ℝ → ℝ, MathlibExt.Biology.Dynamics.FisherKPP.IsFront 1 1 2 U U' →
        ∃ C m₀ : ℝ,
          TendstoUniformly (fun t x => u t (x + (2 * t - 3 / 2 * Real.log t)))
            (fun x => U (x - C)) atTop ∧
          Tendsto (fun t => sSup {x | (1 / 2 : ℝ) ≤ u t x} - (2 * t - 3 / 2 * Real.log t))
            atTop (𝓝 m₀)

/-! ## Fife–McLeod global stability of bistable fronts -/

/-- **Fife–McLeod global exponential stability of bistable fronts** (Fife and McLeod 1977,
Section 2 and Theorem 3.1). Let `f` be `C¹` (only its values on `[0, 1]` matter) and bistable:
`f(0) = f(1) = 0`, `f < 0` on `(0, α)` and `f > 0` on `(α, 1)` for some `α ∈ (0, 1)`,
`f'(0) < 0` and `f'(1) < 0`. Then, for `∂ₜu = ∂ₓₓu + f(u)` on `ℝ`:

1. (existence) there is a traveling front (`IsTravelingFront`) of some speed `c` with strictly
   decreasing profile `U`;
2. (uniqueness) any two traveling fronts have the same speed and profiles that are translates of
   each other;
3. (speed sign) the speed `c` of every traveling front has the sign of `∫₀¹ f`, and in fact
   `c ∫ U'² = ∫₀¹ f`;
4. (global exponential stability) for every continuous `u₀` with values in `[0, 1]`, bounded below
   by some `β > α` near `-∞` and above by some `β < α` near `+∞`, a solution
   (`IsReactionDiffusionSolution`) with initial value `u₀` exists, and for every such solution `u`
   and every traveling front `U` of speed `c` there are `x₀` and `K, ω > 0` with
   `|u(t, x) - U(x - c t - x₀)| ≤ K e^(-ω t)` for all `t > 0` and `x ∈ ℝ`.

Fife and McLeod take `U(-∞) = 0`; here the front is reflected to `U(-∞) = 1`, `U(+∞) = 0`, so the
speed changes sign. -/
theorem_wanted fife_mcleod_bistable_front_stability (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (α : ℝ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hf₀ : f 0 = 0) (hf₁ : f 1 = 0)
    (hf_neg : ∀ s ∈ Set.Ioo 0 α, f s < 0) (hf_pos : ∀ s ∈ Set.Ioo α 1, 0 < f s)
    (hf'₀ : deriv f 0 < 0) (hf'₁ : deriv f 1 < 0) :
    (∃ (c : ℝ) (U U' : ℝ → ℝ), IsTravelingFront f c U U' ∧ StrictAnti U) ∧
    (∀ (c c₂ : ℝ) (U U' V V' : ℝ → ℝ), IsTravelingFront f c U U' →
      IsTravelingFront f c₂ V V' → c₂ = c ∧ ∃ s : ℝ, ∀ z, V z = U (z + s)) ∧
    (∀ (c : ℝ) (U U' : ℝ → ℝ), IsTravelingFront f c U U' →
      (0 < c ↔ 0 < ∫ s in (0 : ℝ)..1, f s) ∧ (c < 0 ↔ (∫ s in (0 : ℝ)..1, f s) < 0) ∧
      c * (∫ z, U' z ^ 2) = ∫ s in (0 : ℝ)..1, f s) ∧
    ∀ u₀ : ℝ → ℝ, Continuous u₀ → (∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) →
      (∃ β, α < β ∧ ∀ᶠ x in atBot, β ≤ u₀ x) → (∃ β, β < α ∧ ∀ᶠ x in atTop, u₀ x ≤ β) →
      (∃ u, IsReactionDiffusionSolution f u₀ u) ∧
      ∀ u, IsReactionDiffusionSolution f u₀ u →
        ∀ (c : ℝ) (U U' : ℝ → ℝ), IsTravelingFront f c U U' →
          ∃ x₀ K ω : ℝ, 0 < K ∧ 0 < ω ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ,
            |u t x - U (x - c * t - x₀)| ≤ K * Real.exp (-(ω * t))

/-! ## Aronson–Weinberger hair-trigger effect and spreading speed -/

/-- **Aronson–Weinberger hair-trigger effect and spreading speed, monostable case** (Aronson and
Weinberger 1975, 1978). Let `f` be `C¹` with `f(0) = f(1) = 0`, `f > 0` on `(0, 1)`, and
`liminf_{s → 0⁺} s^(-(1 + 2 / d)) f(s) > 0`, i.e. `κ s^(1 + 2 / d) ≤ f(s)` on some `(0, δ)` with
`κ, δ > 0` (this holds in particular when `f'(0) > 0`). Let `u₀ : ℝᵈ → ℝ` be measurable with
values in `[0, 1]` and not almost everywhere zero. Then, for `∂ₜu = Δu + f(u)` on `ℝᵈ`:

1. (well-posedness) a solution (`IsReactionDiffusionSolution`) with initial value `u₀` exists;
2. (hair trigger) every such solution tends to `1` locally uniformly on `ℝᵈ`;
3. (positive minimal speed) the minimal one-dimensional front speed `c* = minimalFrontSpeed f`
   is positive;
4. (spreading speed) if `u₀` has compact support, every such solution satisfies, for every
   `ε > 0` and all large `t`: `u(t, x) < ε` whenever `‖x‖ ≥ c t`, for each `c > c*`; and
   `u(t, x) > 1 - ε` whenever `‖x‖ ≤ c t`, for each `0 ≤ c < c*`. -/
theorem_wanted aronson_weinberger_hair_trigger (d : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hf₀ : f 0 = 0) (hf₁ : f 1 = 0) (hf_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < f s)
    (hf_small : ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧
      ∀ s ∈ Set.Ioo 0 δ, κ * s ^ (1 + 2 / (d : ℝ)) ≤ f s)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hu₀ : Measurable u₀)
    (hu₀_mem : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) (hu₀_ne : ¬ u₀ =ᵐ[volume] 0) :
    (∃ u, IsReactionDiffusionSolution f u₀ u) ∧
    (∀ u, IsReactionDiffusionSolution f u₀ u → TendstoLocallyUniformly u (fun _ => 1) atTop) ∧
    0 < minimalFrontSpeed f ∧
    (HasCompactSupport u₀ → ∀ u, IsReactionDiffusionSolution f u₀ u →
      (∀ c : ℝ, minimalFrontSpeed f < c → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ t in atTop, ∀ x, c * t ≤ ‖x‖ → u t x < ε) ∧
      (∀ c : ℝ, 0 ≤ c → c < minimalFrontSpeed f → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ t in atTop, ∀ x, ‖x‖ ≤ c * t → 1 - ε < u t x))

/-- **Aronson–Weinberger spreading speed, bistable case** (Aronson and Weinberger 1975, 1978).
Let `f` be `C¹` and bistable, `f(0) = f(1) = 0`, `f < 0` on `(0, α)` and `f > 0` on `(α, 1)` for
some `α ∈ (0, 1)`, with `∫₀¹ f > 0`, and write `c* = minimalFrontSpeed f`. Then, for
`∂ₜu = Δu + f(u)` on `ℝᵈ`:

1. (positive speed) `c* > 0`;
2. (well-posedness) for every measurable `u₀ : ℝᵈ → ℝ` with values in `[0, 1]`, a solution
   (`IsReactionDiffusionSolution`) with initial value `u₀` exists;
3. (no faster spreading) if moreover `u₀` has compact support, every such solution satisfies, for
   every `c > c*` and `ε > 0`, `u(t, x) < ε` whenever `‖x‖ ≥ c t`, for all large `t`;
4. (threshold and spreading) for every `η > 0` with `α + η < 1` there is `R > 0` such that, if
   moreover `u₀` has compact support and `u₀ ≥ α + η` on some closed ball of radius `R`, every
   such solution tends to `1` locally uniformly and satisfies, for every `0 ≤ c < c*` and
   `ε > 0`, `u(t, x) > 1 - ε` whenever `‖x‖ ≤ c t`, for all large `t`. -/
theorem_wanted aronson_weinberger_bistable_spreading (d : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hf₀ : f 0 = 0) (hf₁ : f 1 = 0)
    (hf_neg : ∀ s ∈ Set.Ioo 0 α, f s < 0) (hf_pos : ∀ s ∈ Set.Ioo α 1, 0 < f s)
    (hf_int : 0 < ∫ s in (0 : ℝ)..1, f s) :
    0 < minimalFrontSpeed f ∧
    (∀ u₀ : EuclideanSpace ℝ (Fin d) → ℝ, Measurable u₀ → (∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) →
      ∃ u, IsReactionDiffusionSolution f u₀ u) ∧
    (∀ u₀ : EuclideanSpace ℝ (Fin d) → ℝ, Measurable u₀ → (∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) →
      HasCompactSupport u₀ → ∀ u, IsReactionDiffusionSolution f u₀ u →
        ∀ c : ℝ, minimalFrontSpeed f < c → ∀ ε : ℝ, 0 < ε →
          ∀ᶠ t in atTop, ∀ x, c * t ≤ ‖x‖ → u t x < ε) ∧
    ∀ η : ℝ, 0 < η → α + η < 1 → ∃ R : ℝ, 0 < R ∧
      ∀ u₀ : EuclideanSpace ℝ (Fin d) → ℝ, Measurable u₀ → (∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) →
        HasCompactSupport u₀ → (∃ x₀, ∀ x ∈ Metric.closedBall x₀ R, α + η ≤ u₀ x) →
        ∀ u, IsReactionDiffusionSolution f u₀ u →
          TendstoLocallyUniformly u (fun _ => 1) atTop ∧
          ∀ c : ℝ, 0 ≤ c → c < minimalFrontSpeed f → ∀ ε : ℝ, 0 < ε →
            ∀ᶠ t in atTop, ∀ x, ‖x‖ ≤ c * t → 1 - ε < u t x

end WantedExt.Biology.SpatialInvasionDispersalEcologyWanted
