/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.NeumannCylinder

/-!
# Well-posedness of the chemotactic reaction–diffusion SIR model

P. Colli, G. Marinoschi, E. Rocca and A. Viguerie model the spatial spread of an airborne
infectious disease on a bounded smooth domain `Ω ⊆ ℝᵈ`, `d = 1, 2, 3`, during `(0, T)`, by the
densities `s`, `i`, `r` of susceptible, infected and removed individuals:

* `∂ₜ s - ∇·(νs ∇s) + β i s / (s + i + r) = 0`,
* `∂ₜ i - ∇·(νi ∇i - χ(x, t, i) ∇s) + φ i - β s i / (s + i + r) = 0`,
* `∂ₜ r - ∇·(νr ∇r) - φ i = 0`,

with the no-flux conditions `∇s·n = (νi ∇i - χ(x, t, i) ∇s)·n = ∇r·n = 0` and the initial data
`(s₀, i₀, r₀)`. The infected move up the gradient of the susceptible density, which is the
Keller–Segel structure with the susceptibles as the chemoattractant.

The module states the four results of the source's analysis: existence of a weak solution for
the regularized problem and for the problem itself, a positive lower bound and strong regularity
for `s`, uniqueness under a Lipschitz sensitivity, and the vanishing-diffusion limit in which
`s` and `r` are no longer diffused.

## Main definitions

* `Model`: the coefficients `νs`, `νi`, `νr`, `β`, `φ` and `χ` of the system.
* `Hypotheses`: the standing assumptions (3.1)–(3.6) on the coefficients and the data.
* `incidence`: the frequency-dependent incidence `β i s / (s + i + r + ε)`.
* `MemCTimeL2`, `HasDualTimeDeriv`, `MemLinftyNeumannH2`: the factors `C([0, T]; H)`,
  `H¹(0, T; V')` and `L^∞(0, T; W)` of the solution classes, with `H = L²(Ω)`, `V = H¹(Ω)` and
  `W = {v ∈ H²(Ω) : ∇v·n = 0 on ∂Ω}`.
* `IsWeakSolution`, `IsStrongSolutionSusceptible`, `IsReducedWeakSolution`: the weak solution of
  the (regularized) system, the strong form of the `s`-equation, and the weak solution of the
  system without diffusion of `s` and `r`.

## Main statements

* `exists_weakSolution_regularized`: the source's Theorem 3.1.
* `wellPosedness_of_chemotactic_reaction_diffusion_SIR`: the source's Theorem 3.2, Propositions
  3.3 and 3.4 and Theorem 3.5.
* `exists_subseq_tendsto_reducedWeakSolution`: the source's Theorem 4.1.

## Conventions

* Fields are functions of `(x, t) ∈ ℝᵈ × ℝ`, and `Q = Ω × (0, T)` is `NeumannCylinder.cylinder`.
  For a smooth `ψ`, `Dψ(z)(eₖ, 0)` is its `k`-th spatial partial derivative and `Dψ(z)(0, 1)` its
  time derivative.
* The weak equations are tested against smooth `ψ` with compact support in `ℝᵈ × (-∞, T)`, which
  need not vanish near `∂Ω`: the vanishing boundary terms are the no-flux conditions, and the
  term `∫_Ω s₀ ψ(·, 0)` is the initial condition. This is the identity obtained from the source's
  variational equalities by moving `∂ₜ` onto the test function, so it needs no more than
  `s, i, r ∈ L²(0, T; V)` and the data in `H`.
* The incidence is written `β i s / (s + i + r + ε)`. With Lean's `x / 0 = 0` its value at
  `ε = 0` where `s + i + r = 0` is `0`, which is the source's convention (3.49).
* Integrals are Lebesgue integrals, `0` for an integrand that is not integrable; each weak
  equation carries the integrability of its own integrand.

## References

* P. Colli, G. Marinoschi, E. Rocca and A. Viguerie, "Chemotaxis-inspired PDE model for airborne
  infectious disease transmission: analysis and simulations", *Journal of Nonlinear Science* 35
  (2025), 28, <https://doi.org/10.1007/s00332-024-10121-8>; preprint arXiv:2404.17506 (2024),
  <https://doi.org/10.48550/arXiv.2404.17506>, whose numbering is used here: system
  (2.15)–(2.19), assumptions (3.1)–(3.6), the regularized system (3.12)–(3.14), Theorems 3.1 and
  3.2 with (3.47)–(3.49), condition (3.53), Propositions 3.3 and 3.4 with (3.54), (3.58) and
  (3.59), condition (3.65) and Theorem 3.5, and the reduced system (4.1)–(4.5) with (4.6) and
  Theorem 4.1.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn
  MemH1On)
open MathlibExt.Analysis.PDE.NeumannCylinder

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ChemotacticSIRWellPosednessWanted

variable {d : ℕ}

/-- **Coefficients of the chemotactic SIR system.** The diffusion coefficients `νs`, `νi`, `νr`
and the contact rate `β` are functions of `(x, t)`, the removal rate `φ` is a constant, and the
chemotactic sensitivity `χ` is a function of `(x, t)` and of the infected density.

Source: P. Colli, G. Marinoschi, E. Rocca and A. Viguerie, arXiv:2404.17506 (2024), system
(2.15)–(2.19) and Table 1. -/
structure Model (d : ℕ) where
  /-- Diffusion coefficient of the susceptible density. -/
  νs : E d × ℝ → ℝ
  /-- Diffusion coefficient of the infected density. -/
  νi : E d × ℝ → ℝ
  /-- Diffusion coefficient of the removed density. -/
  νr : E d × ℝ → ℝ
  /-- Contact rate. -/
  β : E d × ℝ → ℝ
  /-- Removal rate. -/
  φ : ℝ
  /-- Chemotactic sensitivity, a function of the point and of the infected density. -/
  χ : E d × ℝ → ℝ → ℝ

/-- **The same model with constant diffusion of the susceptible and removed densities.** Only
`νs` and `νr` change; `νi`, `β`, `φ` and `χ` are those of `M`.

Source: P. Colli, G. Marinoschi, E. Rocca and A. Viguerie, arXiv:2404.17506 (2024), Section 4
(`νs` and `νr` constant, replaced by sequences `νs,n` and `νr,n`). -/
def Model.withConstantDiffusion (M : Model d) (a b : ℝ) : Model d :=
  { M with νs := fun _ => a, νr := fun _ => b }

/-- **The standing assumptions (3.1)–(3.6).** The diffusion coefficients are bounded between
`νm > 0` and `νM`, the contact rate between `0` and `βM`, the removal rate is positive, the
sensitivity `χ` is a Carathéodory function bounded by `χM` and sublinear with constant `χ₁M`, and
the initial data are square integrable and nonnegative with `s₀ ≤ sM`. The sublinearity is the
source's `|χ(x, t, v)| / v ≤ χ₁M` for `v > 0`.

Source: P. Colli, G. Marinoschi, E. Rocca and A. Viguerie, arXiv:2404.17506 (2024), Section 3,
assumptions (3.1)–(3.6). -/
structure Hypotheses (M : Model d) (Ω : Set (E d)) (T νm νM βM χM χ₁M sM : ℝ)
    (s₀ i₀ r₀ : E d → ℝ) : Prop where
  /-- The space dimension is 1, 2 or 3. -/
  dim : d ∈ ({1, 2, 3} : Set ℕ)
  /-- `Ω` is a bounded domain with smooth boundary. -/
  domain : IsSmoothBoundedDomain Ω
  /-- The final time is positive. -/
  time_pos : 0 < T
  /-- The lower bound on the diffusion coefficients is positive. -/
  νm_pos : 0 < νm
  /-- The diffusion coefficients are essentially bounded on `Q` (3.1). -/
  ν_memLp : MemLp M.νs ⊤ (volume.restrict (cylinder Ω T)) ∧
    MemLp M.νi ⊤ (volume.restrict (cylinder Ω T)) ∧
    MemLp M.νr ⊤ (volume.restrict (cylinder Ω T))
  /-- The diffusion coefficients lie in `[νm, νM]` almost everywhere on `Q` (3.1). -/
  ν_bounds : ∀ᵐ z ∂volume.restrict (cylinder Ω T),
    M.νs z ∈ Icc νm νM ∧ M.νi z ∈ Icc νm νM ∧ M.νr z ∈ Icc νm νM
  /-- The contact rate is essentially bounded on `Q` (3.2). -/
  β_memLp : MemLp M.β ⊤ (volume.restrict (cylinder Ω T))
  /-- The contact rate lies in `[0, βM]` almost everywhere on `Q` (3.2). -/
  β_bounds : ∀ᵐ z ∂volume.restrict (cylinder Ω T), M.β z ∈ Icc 0 βM
  /-- The removal rate is positive (3.3). -/
  φ_pos : 0 < M.φ
  /-- `χ(·, ·, v)` is measurable on `Q` for every `v ≥ 0` (3.4). -/
  χ_measurable : ∀ v : ℝ, 0 ≤ v →
    AEStronglyMeasurable (fun z => M.χ z v) (volume.restrict (cylinder Ω T))
  /-- `χ(x, t, ·)` is continuous on `[0, ∞)` for almost every `(x, t) ∈ Q` (3.4). -/
  χ_continuous : ∀ᵐ z ∂volume.restrict (cylinder Ω T), ContinuousOn (M.χ z) (Ici 0)
  /-- The bound `χM` on the sensitivity is positive (3.5). -/
  χM_pos : 0 < χM
  /-- The sublinearity constant is positive (3.5). -/
  χ₁M_pos : 0 < χ₁M
  /-- `|χ(x, t, v)| ≤ χM` for every `v > 0` and almost every `(x, t) ∈ Q` (3.5). -/
  χ_bounded : ∀ᵐ z ∂volume.restrict (cylinder Ω T), ∀ v : ℝ, 0 < v → |M.χ z v| ≤ χM
  /-- `|χ(x, t, v)| ≤ χ₁M v` for every `v > 0` and almost every `(x, t) ∈ Q` (3.5). -/
  χ_sublinear : ∀ᵐ z ∂volume.restrict (cylinder Ω T), ∀ v : ℝ, 0 < v → |M.χ z v| ≤ χ₁M * v
  /-- The initial data are square integrable on `Ω` (3.6). -/
  data_memLp : MemLp s₀ 2 (volume.restrict Ω) ∧ MemLp i₀ 2 (volume.restrict Ω) ∧
    MemLp r₀ 2 (volume.restrict Ω)
  /-- The bound on the initial susceptible density is positive. -/
  sM_pos : 0 < sM
  /-- The initial data are nonnegative and `s₀ ≤ sM` almost everywhere on `Ω` (3.6). -/
  data_bounds : ∀ᵐ x ∂volume.restrict Ω, s₀ x ∈ Icc 0 sM ∧ 0 ≤ i₀ x ∧ 0 ≤ r₀ x

/-- **Frequency-dependent incidence of the regularized system.** The value
`β i s / (s + i + r + ε)` at a point. For `ε > 0` this is the incidence of the source's
regularized system (3.12)–(3.13). For `ε = 0` it is the incidence of (2.15)–(2.16), with Lean's
`x / 0 = 0` giving the source's convention (3.49) that the term is `0` where `s + i + r = 0`.

Source: P. Colli, G. Marinoschi, E. Rocca and A. Viguerie, arXiv:2404.17506 (2024), systems
(2.15)–(2.16) and (3.12)–(3.13), and convention (3.49). -/
noncomputable def incidence (M : Model d) (ε : ℝ) (s i r : E d × ℝ → ℝ) (z : E d × ℝ) : ℝ :=
  M.β z * i z * s z / (s z + i z + r z + ε)

/-- **Class `C([0, T]; H)` with `H = L²(Ω)`.** For every `t ∈ [0, T]` the slice `f(·, t)` lies in
`L²(Ω)`, and `t ↦ f(·, t)` is continuous into `L²(Ω)` on `[0, T]`.

Source: P. Colli, G. Marinoschi, E. Rocca and A. Viguerie, arXiv:2404.17506 (2024), the solution
class (3.15). -/
def MemCTimeL2 (Ω : Set (E d)) (T : ℝ) (f : E d × ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, MemLp (fun x => f (x, t)) 2 (volume.restrict Ω)) ∧
    ∀ t ∈ Icc 0 T, Tendsto
      (fun u => eLpNorm (fun x => f (x, u) - f (x, t)) 2 (volume.restrict Ω))
      (𝓝[Icc 0 T] t) (𝓝 0)

/-- **`L²(0, T; V)` norm of a smooth function**, `(∬_Q (ψ² + |∇ₓψ|²))^{1/2}` with the classical
spatial partial derivatives `Dψ(z)(eₖ, 0)`.

Source: P. Colli, G. Marinoschi, E. Rocca and A. Viguerie, arXiv:2404.17506 (2024), Section 3
(the pairing of `V'` with `V = H¹(Ω)`). -/
noncomputable def smoothL2VNorm (Ω : Set (E d)) (T : ℝ) (ψ : E d × ℝ → ℝ) : ℝ :=
  √(∫ z in cylinder Ω T, (ψ z ^ 2 + ∑ k, fderiv ℝ ψ z (EuclideanSpace.single k 1, 0) ^ 2))

/-- **Class `H¹(0, T; V')`, for `f ∈ L²(0, T; V)`.** The distributional time derivative of `f` is
bounded on `L²(0, T; V)`: there is `C ≥ 0` with `|∬_Q f ∂ₜψ| ≤ C ‖ψ‖_{L²(0,T;V)}` for every
smooth `ψ` with compact support in `ℝᵈ × (0, T)`, whose support need not avoid `∂Ω`. Together
with `f ∈ L²(0, T; V) ⊆ L²(0, T; V')` this is `f ∈ H¹(0, T; V')`.

Source: P. Colli, G. Marinoschi, E. Rocca and A. Viguerie, arXiv:2404.17506 (2024), the solution
class (3.15) and the duality pairing of Section 3. -/
def HasDualTimeDeriv (Ω : Set (E d)) (T : ℝ) (f : E d × ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : E d × ℝ → ℝ, IsSpaceTimeTestFunction (univ ×ˢ Ioo 0 T) ψ →
    |∫ z in cylinder Ω T, f z * fderiv ℝ ψ z (0, 1)| ≤ C * smoothL2VNorm Ω T ψ

/-- **Class `L^∞(0, T; W)` with `W = {v ∈ H²(Ω) : ∇v·n = 0 on ∂Ω}`.** There are a constant `C`
and measurable families of weak spatial partial derivatives `Df` and of Neumann Laplacians `L`
such that, for almost every `t ∈ (0, T)`, the slice `f(·, t)` has weak partial derivatives
`Df(·, t)`, the Green identity `∫_Ω L(·, t) v = -∫_Ω ∑ₖ Dₖf(·, t) ∂ₖv` holds for every test
function `v` on `ℝᵈ` (whose support need not lie in `Ω`, so that the identity is the Neumann
condition), and the `L²(Ω)` norms of `f(·, t)`, of `Df(·, t)` and of `L(·, t)` are at most `C`.

Source: P. Colli, G. Marinoschi, E. Rocca and A. Viguerie, arXiv:2404.17506 (2024), Section 3
(the space `W`) and estimate (3.59). -/
def MemLinftyNeumannH2 (Ω : Set (E d)) (T : ℝ) (f : E d × ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (Df : Fin d → E d × ℝ → ℝ) (L : E d × ℝ → ℝ),
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∀ k, IsWeakPartialDerivOn Ω k (fun x => f (x, t)) fun x => Df k (x, t)) ∧
      (∀ v : E d → ℝ, IsTestFunctionOn univ v →
        ∫ x in Ω, L (x, t) * v x = -∫ x in Ω, ∑ k, Df k (x, t) * partialDeriv k v x) ∧
      eLpNorm (fun x => f (x, t)) 2 (volume.restrict Ω) ≤ ENNReal.ofReal C ∧
      (∀ k, eLpNorm (fun x => Df k (x, t)) 2 (volume.restrict Ω) ≤ ENNReal.ofReal C) ∧
      eLpNorm (fun x => L (x, t)) 2 (volume.restrict Ω) ≤ ENNReal.ofReal C

/-- **Integrand of the weak `s`-equation**, `-s ∂ₜψ + νs ∇s·∇ψ + β i s / (s + i + r + ε) ψ`.

Source: P. Colli, G. Marinoschi, E. Rocca and A. Viguerie, arXiv:2404.17506 (2024), the first
variational equality of Theorem 3.1, with `∂ₜ` moved onto the test function. -/
noncomputable def susceptibleIntegrand (M : Model d) (ε : ℝ) (s i r : E d × ℝ → ℝ)
    (Ds : Fin d → E d × ℝ → ℝ) (ψ : E d × ℝ → ℝ) (z : E d × ℝ) : ℝ :=
  -(s z * fderiv ℝ ψ z (0, 1)) +
      M.νs z * ∑ k, Ds k z * fderiv ℝ ψ z (EuclideanSpace.single k 1, 0) +
    incidence M ε s i r z * ψ z

/-- **Integrand of the weak `i`-equation**,
`-i ∂ₜψ + (νi ∇i - χ(·, ·, i) ∇s)·∇ψ + φ i ψ - β i s / (s + i + r + ε) ψ`.

Source: P. Colli, G. Marinoschi, E. Rocca and A. Viguerie, arXiv:2404.17506 (2024), the second
variational equality of Theorem 3.1, with `∂ₜ` moved onto the test function. -/
noncomputable def infectedIntegrand (M : Model d) (ε : ℝ) (s i r : E d × ℝ → ℝ)
    (Ds Di : Fin d → E d × ℝ → ℝ) (ψ : E d × ℝ → ℝ) (z : E d × ℝ) : ℝ :=
  -(i z * fderiv ℝ ψ z (0, 1)) +
      ∑ k, (M.νi z * Di k z - M.χ z (i z) * Ds k z) *
        fderiv ℝ ψ z (EuclideanSpace.single k 1, 0) +
    M.φ * i z * ψ z - incidence M ε s i r z * ψ z

/-- **Integrand of the weak `r`-equation**, `-r ∂ₜψ + νr ∇r·∇ψ - φ i ψ`.

Source: P. Colli, G. Marinoschi, E. Rocca and A. Viguerie, arXiv:2404.17506 (2024), the third
variational equality of Theorem 3.1, with `∂ₜ` moved onto the test function. -/
noncomputable def removedIntegrand (M : Model d) (i r : E d × ℝ → ℝ)
    (Dr : Fin d → E d × ℝ → ℝ) (ψ : E d × ℝ → ℝ) (z : E d × ℝ) : ℝ :=
  -(r z * fderiv ℝ ψ z (0, 1)) +
      M.νr z * ∑ k, Dr k z * fderiv ℝ ψ z (EuclideanSpace.single k 1, 0) -
    M.φ * i z * ψ z

/-- **Weak solution of the chemotactic SIR system.** The triplet `(s, i, r)` lies in
`(H¹(0, T; V') ∩ C([0, T]; H) ∩ L²(0, T; V))³` — `HasWeakSpatialPartials` for the factor
`L²(0, T; V)`, `MemCTimeL2` and `HasDualTimeDeriv` for the other two — and, for every smooth `ψ`
with compact support in `ℝᵈ × (-∞, T)`, the three weak equations

`∬_Q (-u ∂ₜψ + flux·∇ψ + reaction ψ) = ∫_Ω u₀ ψ(·, 0)`

hold, with the integrands `susceptibleIntegrand`, `infectedIntegrand` and `removedIntegrand`,
each required to be integrable on `Q`. Since the test functions do not vanish near `∂Ω`, the
equations carry the no-flux conditions (2.18); their right-hand sides carry the initial
conditions (2.19). For `ε > 0` this is the weak solution of the regularized system
(3.12)–(3.14), for `ε = 0` the weak solution of (2.15)–(2.19).

Source: P. Colli, G. Marinoschi, E. Rocca and A. Viguerie, arXiv:2404.17506 (2024), systems
(2.15)–(2.19) and (3.12)–(3.14), the solution class (3.15) and the variational equalities of
Theorem 3.1. -/
def IsWeakSolution (M : Model d) (Ω : Set (E d)) (T ε : ℝ) (s₀ i₀ r₀ : E d → ℝ)
    (s i r : E d × ℝ → ℝ) : Prop :=
  ∃ Ds Di Dr : Fin d → E d × ℝ → ℝ,
    HasWeakSpatialPartials Ω T s Ds ∧ HasWeakSpatialPartials Ω T i Di ∧
    HasWeakSpatialPartials Ω T r Dr ∧
    MemCTimeL2 Ω T s ∧ MemCTimeL2 Ω T i ∧ MemCTimeL2 Ω T r ∧
    HasDualTimeDeriv Ω T s ∧ HasDualTimeDeriv Ω T i ∧ HasDualTimeDeriv Ω T r ∧
    ∀ ψ : E d × ℝ → ℝ, IsSpaceTimeTestFunction (univ ×ˢ Iio T) ψ →
      IntegrableOn (susceptibleIntegrand M ε s i r Ds ψ) (cylinder Ω T) ∧
      IntegrableOn (infectedIntegrand M ε s i r Ds Di ψ) (cylinder Ω T) ∧
      IntegrableOn (removedIntegrand M i r Dr ψ) (cylinder Ω T) ∧
      IntegrableOn (fun x => s₀ x * ψ (x, 0)) Ω ∧
      IntegrableOn (fun x => i₀ x * ψ (x, 0)) Ω ∧
      IntegrableOn (fun x => r₀ x * ψ (x, 0)) Ω ∧
      (∫ z in cylinder Ω T, susceptibleIntegrand M ε s i r Ds ψ z) =
        ∫ x in Ω, s₀ x * ψ (x, 0) ∧
      (∫ z in cylinder Ω T, infectedIntegrand M ε s i r Ds Di ψ z) =
        ∫ x in Ω, i₀ x * ψ (x, 0) ∧
      (∫ z in cylinder Ω T, removedIntegrand M i r Dr ψ z) = ∫ x in Ω, r₀ x * ψ (x, 0)

/-- **Condition (3.53): the initial susceptible density is bounded below.** There is `c > 0` with
`c ≤ s₀` almost everywhere on `Ω`, that is, `1 / s₀ ∈ L^∞(Ω)`.

Source: P. Colli, G. Marinoschi, E. Rocca and A. Viguerie, arXiv:2404.17506 (2024), condition
(3.53). -/
def InitialLowerBound (Ω : Set (E d)) (s₀ : E d → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂volume.restrict Ω, c ≤ s₀ x

/-- **Condition (3.58).** The diffusion coefficient `νs` is constant, the contact rate lies in
`L²(0, T; V)`, and the initial susceptible density lies in `W = {v ∈ H²(Ω) : ∇v·n = 0 on ∂Ω}`
(`MemNeumannH2`).

Source: P. Colli, G. Marinoschi, E. Rocca and A. Viguerie, arXiv:2404.17506 (2024), condition
(3.58). -/
def RegularData (M : Model d) (Ω : Set (E d)) (T : ℝ) (s₀ : E d → ℝ) : Prop :=
  (∃ a : ℝ, M.νs = fun _ => a) ∧ (∃ Dβ : Fin d → E d × ℝ → ℝ,
    HasWeakSpatialPartials Ω T M.β Dβ) ∧ MemNeumannH2 Ω s₀

/-- **Condition (3.65): the sensitivity is Lipschitz in the infected density.** There is `LM`
with `|χ(x, t, v₁) - χ(x, t, v₂)| ≤ LM |v₁ - v₂|` for all `v₁, v₂ ≥ 0` and almost every
`(x, t) ∈ Q`.

Source: P. Colli, G. Marinoschi, E. Rocca and A. Viguerie, arXiv:2404.17506 (2024), condition
(3.65). -/
def LipschitzSensitivity (M : Model d) (Ω : Set (E d)) (T : ℝ) : Prop :=
  ∃ LM : ℝ, ∀ᵐ z ∂volume.restrict (cylinder Ω T), ∀ v₁ v₂ : ℝ, 0 ≤ v₁ → 0 ≤ v₂ →
    |M.χ z v₁ - M.χ z v₂| ≤ LM * |v₁ - v₂|

/-- **The susceptible density is a strong solution.** The component `s` has a Neumann Laplacian
`Ls` on `Q` (`HasNeumannLaplacian`, so `s(·, t) ∈ W` weakly), a time derivative `ds ∈ L²(Q)` with
initial value `s₀` (`HasWeakTimeDerivInitial`) whose own spatial weak partial derivatives lie in
`L²(Q)`, so that `s ∈ H¹(0, T; V)`, it lies in `L^∞(0, T; W)` (`MemLinftyNeumannH2`), and the
equation `∂ₜ s - νs Δs + β i s / (s + i + r + ε) = 0` holds almost everywhere on `Q`.

Source: P. Colli, G. Marinoschi, E. Rocca and A. Viguerie, arXiv:2404.17506 (2024), equation
(2.15) and Proposition 3.4 with estimate (3.59). -/
def IsStrongSolutionSusceptible (M : Model d) (Ω : Set (E d)) (T ε : ℝ) (s₀ : E d → ℝ)
    (s i r : E d × ℝ → ℝ) : Prop :=
  ∃ (Ds Dds : Fin d → E d × ℝ → ℝ) (Ls ds : E d × ℝ → ℝ),
    HasNeumannLaplacian Ω T s Ds Ls ∧ HasWeakTimeDerivInitial Ω T s ds s₀ ∧
    HasWeakSpatialPartials Ω T ds Dds ∧ MemLinftyNeumannH2 Ω T s ∧
    ∀ᵐ z ∂volume.restrict (cylinder Ω T),
      ds z - M.νs z * Ls z + incidence M ε s i r z = 0

/-- **Weak solution of the system without diffusion of the susceptible and removed densities.**
The susceptible and removed densities have time derivatives in `L²(Q)` with the initial values
`s₀` and `r₀`, and satisfy `∂ₜ s + β i s / (s + i + r) = 0` and `∂ₜ r - φ i = 0` almost
everywhere on `Q`; the infected density satisfies the same weak equation as in the full system,
in which `∇s` still appears through the chemotactic flux.

Source: P. Colli, G. Marinoschi, E. Rocca and A. Viguerie, arXiv:2404.17506 (2024), the reduced
system (4.1)–(4.5). -/
def IsReducedWeakSolution (M : Model d) (Ω : Set (E d)) (T : ℝ) (s₀ i₀ r₀ : E d → ℝ)
    (s i r : E d × ℝ → ℝ) : Prop :=
  ∃ (ds dr : E d × ℝ → ℝ) (Ds Di : Fin d → E d × ℝ → ℝ),
    HasWeakTimeDerivInitial Ω T s ds s₀ ∧ HasWeakTimeDerivInitial Ω T r dr r₀ ∧
    HasWeakSpatialPartials Ω T s Ds ∧ HasWeakSpatialPartials Ω T i Di ∧
    MemCTimeL2 Ω T i ∧ HasDualTimeDeriv Ω T i ∧
    (∀ᵐ z ∂volume.restrict (cylinder Ω T), ds z + incidence M 0 s i r z = 0) ∧
    (∀ᵐ z ∂volume.restrict (cylinder Ω T), dr z - M.φ * i z = 0) ∧
    ∀ ψ : E d × ℝ → ℝ, IsSpaceTimeTestFunction (univ ×ˢ Iio T) ψ →
      IntegrableOn (infectedIntegrand M 0 s i r Ds Di ψ) (cylinder Ω T) ∧
      IntegrableOn (fun x => i₀ x * ψ (x, 0)) Ω ∧
      (∫ z in cylinder Ω T, infectedIntegrand M 0 s i r Ds Di ψ z) =
        ∫ x in Ω, i₀ x * ψ (x, 0)

/-- **Existence for the regularized problem** (Colli, Marinoschi, Rocca and Viguerie, Theorem
3.1 with (3.15), (3.16) and (3.12)–(3.14)). Under the standing assumptions (3.1)–(3.6) and for
every `ε > 0`, the system whose incidence denominator is bounded away from zero by `ε` has a
weak solution in `(H¹(0, T; V') ∩ C([0, T]; H) ∩ L²(0, T; V))³` with `0 ≤ s ≤ sM`, `i ≥ 0` and
`r ≥ 0` almost everywhere on `Q`. This is the approximating problem whose limit as `ε → 0` gives
the weak solution of the chemotactic SIR system.

Source: P. Colli, G. Marinoschi, E. Rocca and A. Viguerie, "Chemotaxis-inspired PDE model for
airborne infectious disease transmission: analysis and simulations", *Journal of Nonlinear
Science* 35 (2025), 28, https://doi.org/10.1007/s00332-024-10121-8; preprint arXiv:2404.17506
(2024), Theorem 3.1 with (3.15), (3.16) and the weak formulation of (3.12)–(3.14). -/
theorem_wanted exists_weakSolution_regularized {Ω : Set (E d)} {M : Model d}
    {T νm νM βM χM χ₁M sM ε : ℝ} {s₀ i₀ r₀ : E d → ℝ}
    (hyp : Hypotheses M Ω T νm νM βM χM χ₁M sM s₀ i₀ r₀) (hε : 0 < ε) :
    ∃ s i r : E d × ℝ → ℝ, IsWeakSolution M Ω T ε s₀ i₀ r₀ s i r ∧
      ∀ᵐ z ∂volume.restrict (cylinder Ω T), s z ∈ Icc 0 sM ∧ 0 ≤ i z ∧ 0 ≤ r z

/-- **Well-posedness of the chemotactic reaction–diffusion SIR model** (Colli, Marinoschi, Rocca
and Viguerie, Theorem 3.2, Propositions 3.3 and 3.4 and Theorem 3.5). Under the standing
assumptions (3.1)–(3.6), the system (2.15)–(2.19) has a weak solution `(s, i, r)` in
`(H¹(0, T; V') ∩ C([0, T]; H) ∩ L²(0, T; V))³` with `0 ≤ s ≤ sM`, `i ≥ 0` and `r ≥ 0` almost
everywhere on `Q`, where the incidence is `0` where `s + i + r = 0` (3.49), and moreover:

* if the initial susceptible density is bounded below by a positive constant (3.53), then
  `s ≥ sm` almost everywhere on `Q` for some `sm > 0` (Proposition 3.3, (3.54));
* if in addition `νs` is constant, `β ∈ L²(0, T; V)` and `s₀ ∈ W` (3.58), then `s` is a strong
  solution of (2.15), lying in `H¹(0, T; V) ∩ L^∞(0, T; W)` (Proposition 3.4, (3.59));
* if moreover `χ(x, t, ·)` is Lipschitz on `[0, ∞)` uniformly in `(x, t)` (3.65), then the weak
  solution is unique: every weak solution of the system agrees with `(s, i, r)` almost
  everywhere on `Q` (Theorem 3.5).

Source: P. Colli, G. Marinoschi, E. Rocca and A. Viguerie, "Chemotaxis-inspired PDE model for
airborne infectious disease transmission: analysis and simulations", *Journal of Nonlinear
Science* 35 (2025), 28, https://doi.org/10.1007/s00332-024-10121-8; preprint arXiv:2404.17506
(2024), Theorem 3.2 with (3.47)–(3.49), Proposition 3.3 with (3.53)–(3.54), Proposition 3.4 with
(3.58)–(3.59), and Theorem 3.5 with (3.65). -/
theorem_wanted wellPosedness_of_chemotactic_reaction_diffusion_SIR {Ω : Set (E d)} {M : Model d}
    {T νm νM βM χM χ₁M sM : ℝ} {s₀ i₀ r₀ : E d → ℝ}
    (hyp : Hypotheses M Ω T νm νM βM χM χ₁M sM s₀ i₀ r₀) :
    ∃ s i r : E d × ℝ → ℝ, IsWeakSolution M Ω T 0 s₀ i₀ r₀ s i r ∧
      (∀ᵐ z ∂volume.restrict (cylinder Ω T), s z ∈ Icc 0 sM ∧ 0 ≤ i z ∧ 0 ≤ r z) ∧
      (InitialLowerBound Ω s₀ → ∃ sm : ℝ, 0 < sm ∧
        ∀ᵐ z ∂volume.restrict (cylinder Ω T), sm ≤ s z) ∧
      (InitialLowerBound Ω s₀ → RegularData M Ω T s₀ →
        IsStrongSolutionSusceptible M Ω T 0 s₀ s i r) ∧
      (InitialLowerBound Ω s₀ → RegularData M Ω T s₀ → LipschitzSensitivity M Ω T →
        ∀ s' i' r' : E d × ℝ → ℝ, IsWeakSolution M Ω T 0 s₀ i₀ r₀ s' i' r' →
          ∀ᵐ z ∂volume.restrict (cylinder Ω T), s' z = s z ∧ i' z = i z ∧ r' z = r z)

/-- **Vanishing diffusion of the susceptible and removed densities** (Colli, Marinoschi, Rocca
and Viguerie, Theorem 4.1). Let the standing assumptions (3.1)–(3.6) hold for every member of
two sequences of constant diffusion coefficients `νs,n` and `νr,n`, positive, strictly
decreasing and converging to `0`, let the initial susceptible density be bounded below by a
positive constant (3.53), and let `β ∈ L²(0, T; V)` and `s₀, r₀ ∈ V` (4.6). Let
`(sₙ, iₙ, rₙ)` be weak solutions of the corresponding systems, with `sm ≤ sₙ ≤ sM`, `iₙ ≥ 0`
and `rₙ ≥ 0` almost everywhere on `Q` for a common `sm > 0`, as Theorem 3.2 and Proposition 3.3
give. Then along a subsequence `sₙ` and `rₙ` converge in `C([0, T]; H)`, `iₙ` converges in
`L²(0, T; H)`, all three converge almost everywhere on `Q`, and the limit is a weak solution of
the reduced system (4.1)–(4.5), in which the susceptible and removed densities are no longer
diffused.

Source: P. Colli, G. Marinoschi, E. Rocca and A. Viguerie, "Chemotaxis-inspired PDE model for
airborne infectious disease transmission: analysis and simulations", *Journal of Nonlinear
Science* 35 (2025), 28, https://doi.org/10.1007/s00332-024-10121-8; preprint arXiv:2404.17506
(2024), the reduced system (4.1)–(4.5) and Theorem 4.1 with (4.6) and (4.12)–(4.16). -/
theorem_wanted exists_subseq_tendsto_reducedWeakSolution {Ω : Set (E d)} {M : Model d}
    {T νM βM χM χ₁M sM sm : ℝ} {νm νsn νrn : ℕ → ℝ} {s₀ i₀ r₀ : E d → ℝ}
    {sseq iseq rseq : ℕ → E d × ℝ → ℝ}
    (hyp : ∀ n, Hypotheses (M.withConstantDiffusion (νsn n) (νrn n)) Ω T (νm n) νM βM χM χ₁M sM
      s₀ i₀ r₀)
    (hνs_pos : ∀ n, 0 < νsn n) (hνr_pos : ∀ n, 0 < νrn n)
    (hνs_anti : StrictAnti νsn) (hνr_anti : StrictAnti νrn)
    (hνs_lim : Tendsto νsn atTop (𝓝 0)) (hνr_lim : Tendsto νrn atTop (𝓝 0))
    (hs₀ : InitialLowerBound Ω s₀)
    (hβ : ∃ Dβ : Fin d → E d × ℝ → ℝ, HasWeakSpatialPartials Ω T M.β Dβ)
    (hs₀V : MemH1On Ω s₀) (hr₀V : MemH1On Ω r₀) (hsm : 0 < sm)
    (hsol : ∀ n, IsWeakSolution (M.withConstantDiffusion (νsn n) (νrn n)) Ω T 0 s₀ i₀ r₀
      (sseq n) (iseq n) (rseq n))
    (hbound : ∀ n, ∀ᵐ z ∂volume.restrict (cylinder Ω T),
      sseq n z ∈ Icc sm sM ∧ 0 ≤ iseq n z ∧ 0 ≤ rseq n z) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ s i r : E d × ℝ → ℝ,
      IsReducedWeakSolution M Ω T s₀ i₀ r₀ s i r ∧
      Tendsto (fun n => ⨆ t ∈ Icc 0 T,
        eLpNorm (fun x => sseq (σ n) (x, t) - s (x, t)) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => ⨆ t ∈ Icc 0 T,
        eLpNorm (fun x => rseq (σ n) (x, t) - r (x, t)) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun z => iseq (σ n) z - i z) 2
        (volume.restrict (cylinder Ω T))) atTop (𝓝 0) ∧
      ∀ᵐ z ∂volume.restrict (cylinder Ω T),
        Tendsto (fun n => sseq (σ n) z) atTop (𝓝 (s z)) ∧
        Tendsto (fun n => iseq (σ n) z) atTop (𝓝 (i z)) ∧
        Tendsto (fun n => rseq (σ n) z) atTop (𝓝 (r z))

end WantedExt.Biology.Epidemiology.ChemotacticSIRWellPosednessWanted
