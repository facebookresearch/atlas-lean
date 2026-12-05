/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Backward bifurcation in a Black Sigatoka host–pathogen model

Afful and Gordillo model Black Sigatoka disease of banana (host biomass split into
healthy `H`, partially resistant `R`, exposed `E` and infected `I` leaf biomass, with
asexual conidia `A` and sexual ascospores `S`) by the system (2.4)–(2.5), with
transmission rate `β = β₀Π` depending on humidity and temperature through the climate
factor `Π`, and ascospore production `α g(I) I` with mating function
`g(I) = λI/(1+λI)` (mate limitation: `g(I)I ~ I²` near `I = 0`).

Their Theorem 1, via the Castillo-Chavez–Song center-manifold theorem
(Theorem 4.1(i)), says: (1) since ascospore production is quadratic near the
disease-free state, only conidia enter the basic reproduction number, which is the
spectral radius of the `3 × 3` next-generation matrix on `(E, I, A)` and equals the
closed form (3.3); (2) at the base transmission rate `β₀*` where `R₀ = 1`, with the
bifurcation coefficients `a`, `b` built from the second derivatives of the vector
field and normalized zero-eigenvectors `w`, `v`, the model undergoes a backward
bifurcation when `a > 0`, `b > 0` and `λ > λ^crit`: for `β₀ < β₀*` close to `β₀*`
the disease-free equilibrium `E⁰` is locally asymptotically stable and an unstable
endemic equilibrium bifurcates from it, while for `β₀ > β₀*` close to `β₀*` the
equilibrium `E⁰` is unstable.

Stating notes. `N = H + R + E + I` is the source's total leaf biomass, partitioned
into the four leaf compartments (Section 2); the infected compartments for `R₀` are
`(E, I, A)`, with `S` excluded since `g(I)I` vanishes quadratically (Section 3.2).
`ParamHyps` supplies the source's parameter conditions: `β₀, K_h, T̂, σ²_T > 0`
(Eq. (2.1)), `θ, ψ > 0`, `α, λ > 0`, `δ ∈ [0, 1]`, `κ` a fraction, positive rates
(Table 2), `ρ ≥ 0` (allowing no sanitation), and the non-degeneracy
`δκ + (1 - δ) > 0` tacit in the source's `β₀*`. That the Jacobian at `(E⁰, β₀*)`
has a simple zero eigenvalue with all other eigenvalues of negative real part is
stated as hypotheses; the source derives it from the characteristic polynomial
(3.14). "Endemic" means all six components nonnegative and the infection and spore
components `E`, `I`, `A`, `S` strictly positive, in the sense of Castillo-Chavez–Song
Theorem 4.1 and its Remark 1 (positive in the infected coordinates, nonnegative in
the others): at the boundary values `κ = 0` every equilibrium has `H = 0` and at
`κ = 1` every equilibrium has `R = 0`, so an unrecruited host compartment is allowed
to vanish. "Unstable" means not Lyapunov stable; local asymptotic stability means
Lyapunov stable and locally attractive. The bifurcating branch is a curve `e(β₀) → E⁰`
of equilibria distinct from `E⁰`. The numerically observed stable endemic coexistence
for `R₀ < 1` is deliberately not stated: the source shows it only numerically.

Sources: B. A. Afful, L. F. Gordillo, "The Curse of Black Sigatoka: A Backward
Bifurcation Perspective", _Bulletin of Mathematical Biology_ 88(11) (2026), 202,
model (Section 2), basic reproduction number (Section 3) and Theorem 1,
`https://doi.org/10.1007/s11538-026-01769-2` (preprint arXiv:2604.26060).
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

namespace WantedExt.Biology.BlackSigatokaBackwardBifurcationWanted

open Filter Topology
open scoped Matrix

/-- Model parameters (source Tables 1–2): recruitment `Λ`, susceptible fraction `κ`,
resistance efficacy `δ`, base transmission `β₀`, latency `γ`, sanitation removal `ρ`,
conidia production `η`, ascospore production `α`, leaf decay `μ`, spore mortality `μP`,
spore dispersal rates `θ` (sexual) and `ψ` (asexual), mating rate `lam`, humidity `h`,
humidity half-saturation `Kh`, temperature `T`, optimal temperature `That` and
temperature tolerance `σT`. -/
structure Params where
  Λ : ℝ
  κ : ℝ
  δ : ℝ
  β₀ : ℝ
  γ : ℝ
  ρ : ℝ
  η : ℝ
  α : ℝ
  μ : ℝ
  μP : ℝ
  θ : ℝ
  ψ : ℝ
  lam : ℝ
  h : ℝ
  Kh : ℝ
  T : ℝ
  That : ℝ
  σT : ℝ

/-- Source-backed parameter hypotheses: positivity of the rates (Eqs. (2.1)–(2.3) and
Table 2), `κ` and `δ` fractions (Section 2.3), `σT ≠ 0` (i.e. `σ²_T > 0`, Eq. (2.1)),
`ρ ≥ 0` (allowing no sanitation), and the non-degeneracy `δκ + (1 - δ) > 0` making
`β₀*` well-defined. -/
structure ParamHyps (P : Params) : Prop where
  hΛ : 0 < P.Λ
  hκ0 : 0 ≤ P.κ
  hκ1 : P.κ ≤ 1
  hδ0 : 0 ≤ P.δ
  hδ1 : P.δ ≤ 1
  hnondeg : 0 < P.δ * P.κ + (1 - P.δ)
  hβ₀ : 0 < P.β₀
  hγ : 0 < P.γ
  hρ : 0 ≤ P.ρ
  hη : 0 < P.η
  hα : 0 < P.α
  hμ : 0 < P.μ
  hμP : 0 < P.μP
  hθ : 0 < P.θ
  hψ : 0 < P.ψ
  hlam : 0 < P.lam
  hh : 0 < P.h
  hKh : 0 < P.Kh
  hThat : 0 < P.That
  hσT : P.σT ≠ 0

/-- Climate factor `Π = (h/(h+K_h))·exp(-(T-T̂)²/(2σ_T²))`, Eq. (2.1). -/
noncomputable def climatePi (P : Params) : ℝ :=
  (P.h / (P.h + P.Kh)) * Real.exp (-(P.T - P.That) ^ 2 / (2 * P.σT ^ 2))

/-- Effective transmission rate `β = β₀·Π`, Eq. (2.1). -/
noncomputable def transRate (P : Params) (b₀ : ℝ) : ℝ :=
  b₀ * climatePi P

/-- Total leaf biomass `N = H + R + E + I` (source Section 2), on
`x = (H, R, E, I, A, S)`. -/
noncomputable def totalBio (x : Fin 6 → ℝ) : ℝ :=
  x 0 + x 1 + x 2 + x 3

/-- Mating function `g(I) = λI/(1+λI)`, Eq. (2.3). -/
noncomputable def mateFun (P : Params) (I : ℝ) : ℝ :=
  P.lam * I / (1 + P.lam * I)

/-- The vector field `f(x, β₀)` of the system (2.4)–(2.5) on
`x = (H, R, E, I, A, S)`. -/
noncomputable def field (P : Params) (x : Fin 6 → ℝ) (b₀ : ℝ) : Fin 6 → ℝ :=
  let β := transRate P b₀
  let Θ := P.θ * x 5 + P.ψ * x 4 / totalBio x
  ![P.κ * P.Λ - β * Θ * x 0 - P.μ * x 0,
    (1 - P.κ) * P.Λ - (1 - P.δ) * β * Θ * x 1 - P.μ * x 1,
    β * Θ * (x 0 + (1 - P.δ) * x 1) - (P.γ + P.μ) * x 2,
    P.γ * x 2 - (P.μ + P.ρ) * x 3,
    P.η * x 3 - (P.μP + P.ρ) * x 4,
    P.α * mateFun P (x 3) * x 3 - (P.μP + P.ρ) * x 5]

/-- Disease-free equilibrium `E⁰ = (κΛ/μ, (1-κ)Λ/μ, 0, 0, 0, 0)`, Eq. (3.1). -/
noncomputable def dfe (P : Params) : Fin 6 → ℝ :=
  ![P.κ * P.Λ / P.μ, (1 - P.κ) * P.Λ / P.μ, 0, 0, 0, 0]

/-- New-infection Jacobian `ℱ(E⁰)` on `(E, I, A)` (source Section 3.2). Only the
`E` row is nonzero: ascospore production is quadratic near the disease-free state,
so only conidia enter. -/
noncomputable def nextGenF (P : Params) (β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, β * P.ψ * (P.κ * P.δ + (1 - P.δ)); 0, 0, 0; 0, 0, 0]

/-- Transition Jacobian `𝒱(E⁰)` on `(E, I, A)` (source Section 3.2). -/
noncomputable def nextGenV (P : Params) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![P.γ + P.μ, 0, 0; -P.γ, P.μ + P.ρ, 0; 0, -P.η, P.μP + P.ρ]

/-- Basic reproduction number `R₀ = σ(ℱ𝒱⁻¹)`, the spectral radius of the
next-generation matrix (source Section 3.2); this instantiates
`MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0` on `(E, I, A)`. -/
noncomputable def r0Spec (P : Params) (β : ℝ) : ℝ :=
  (spectralRadius ℂ ((nextGenF P β * (nextGenV P)⁻¹).map (algebraMap ℝ ℂ))).toReal

/-- Closed form of `R₀`, Eq. (3.3). -/
noncomputable def r0Closed (P : Params) (β : ℝ) : ℝ :=
  β * P.ψ * P.η * P.γ * (P.δ * P.κ + (1 - P.δ)) /
    ((P.γ + P.μ) * (P.μP + P.ρ) * (P.μ + P.ρ))

/-- Critical base transmission rate `β₀*` at which `R₀ = 1`, Eq. (3.11). -/
noncomputable def betaStar (P : Params) : ℝ :=
  (P.γ + P.μ) * (P.μP + P.ρ) * (P.μ + P.ρ) /
    (climatePi P * P.ψ * P.η * P.γ * (P.δ * P.κ + (1 - P.δ)))

/-- Critical mating rate `λ^crit`, Eq. (3.10). -/
noncomputable def lambdaCrit (P : Params) : ℝ :=
  betaStar P * climatePi P * P.μ * P.ψ ^ 2 * P.η ^ 2 *
      ((1 - P.δ) + P.δ * P.κ * (2 + P.δ)) /
    (P.α * P.θ * P.Λ ^ 2 * (P.μP + P.ρ) * (P.δ * P.κ + (1 - P.δ)))

/-- Partial derivative `∂f/∂xⱼ` at `x`. -/
noncomputable def partialDeriv (f : (Fin 6 → ℝ) → ℝ) (j : Fin 6)
    (x : Fin 6 → ℝ) : ℝ :=
  deriv (fun t : ℝ => f (Function.update x j t)) (x j)

/-- Second partial derivative `∂²f/∂xᵢ∂xⱼ` at `x`. -/
noncomputable def secondPartial (f : (Fin 6 → ℝ) → ℝ) (i j : Fin 6)
    (x : Fin 6 → ℝ) : ℝ :=
  deriv (fun s : ℝ => partialDeriv f j (Function.update x i s)) (x i)

/-- Mixed second partial derivative `∂²fₖ/∂xᵢ∂β₀` at `(x, β₀)`. -/
noncomputable def mixedPartialBeta (P : Params) (k i : Fin 6) (x : Fin 6 → ℝ)
    (b₀ : ℝ) : ℝ :=
  deriv (fun s : ℝ => deriv (fun b : ℝ => field P (Function.update x i s) b k) b₀)
    (x i)

/-- Jacobian `𝒥(x, β₀)` with entries `∂fₖ/∂xᵢ`, Eq. (3.12) at `(E⁰, β₀*)`. -/
noncomputable def jacobian (P : Params) (x : Fin 6 → ℝ) (b₀ : ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun k i => partialDeriv (fun y => field P y b₀ k) i x

/-- Center-manifold bifurcation coefficient `a` (source Theorem 1). -/
noncomputable def bifurcA (P : Params) (v w : Fin 6 → ℝ) (x : Fin 6 → ℝ)
    (b₀ : ℝ) : ℝ :=
  ∑ k, ∑ i, ∑ j, v k * w i * w j * secondPartial (fun y => field P y b₀ k) i j x

/-- Center-manifold bifurcation coefficient `b` (source Theorem 1). -/
noncomputable def bifurcB (P : Params) (v w : Fin 6 → ℝ) (x : Fin 6 → ℝ)
    (b₀ : ℝ) : ℝ :=
  ∑ k, ∑ i, v k * w i * mixedPartialBeta P k i x b₀

/-- Lyapunov stability of `e` for `x' = F x` on `[0, ∞)`: solutions starting near
`e` stay near `e`. Integral curves are `IsIntegralCurveOn` curves on `Set.Ici 0`,
as in `WantedExt.Biology.Epidemiology.NonlinearIncidenceGlobalStabilityWanted`. -/
def IsLyapunovStable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V → V) (e : V) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → V, IsIntegralCurveOn x (fun _ => F) (Set.Ici 0) →
    dist (x 0) e < δ → ∀ t, 0 ≤ t → dist (x t) e < ε

/-- Local attractivity of `e` for `x' = F x`: solutions starting near `e` tend
to `e`. -/
def IsLocallyAttractive {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V → V) (e : V) : Prop :=
  ∃ δ > 0, ∀ x : ℝ → V, IsIntegralCurveOn x (fun _ => F) (Set.Ici 0) →
    dist (x 0) e < δ → Tendsto x atTop (𝓝 e)

/-- Local asymptotic stability: Lyapunov stable and locally attractive. -/
def IsLocallyAsymptoticallyStable {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (F : V → V) (e : V) : Prop :=
  IsLyapunovStable F e ∧ IsLocallyAttractive F e

/-- **Backward bifurcation in the Black Sigatoka model** (Afful–Gordillo 2026,
Theorem 1, via Castillo-Chavez–Song Theorem 4.1(i)). (1) The basic reproduction
number, the spectral radius of the next-generation matrix on `(E, I, A)`, equals
the closed form (3.3); at `β₀*` it equals `1`. The disease-free equilibrium `E⁰`
is an equilibrium for every `β₀`. (2) For normalized zero-eigenvectors `w`, `v`
of the Jacobian at `(E⁰, β₀*)`, when the zero eigenvalue is simple, all other
eigenvalues have negative real part, `a > 0`, `b > 0` and `λ > λ^crit`: for
`β₀ < β₀*` close to `β₀*`, `R₀ < 1` and `E⁰` is locally asymptotically stable,
and an unstable endemic equilibrium bifurcates from `E⁰` (nonnegative in all
compartments, strictly positive in `E`, `I`, `A`, `S`, so an unrecruited host
compartment may vanish); for `β₀ > β₀*` close to `β₀*`, `R₀ > 1` and `E⁰` is
unstable. No stable endemic equilibrium is claimed.

Source: Afful and Gordillo (2026), Theorem 1. -/
theorem_wanted r0_and_backwardBifurcation (P : Params) (hP : ParamHyps P) :
    r0Spec P (transRate P P.β₀) = r0Closed P (transRate P P.β₀)
    ∧ r0Closed P (transRate P (betaStar P)) = 1
    ∧ (∀ b₀ : ℝ, field P (dfe P) b₀ = 0)
    ∧ ∀ w v : Fin 6 → ℝ,
      jacobian P (dfe P) (betaStar P) *ᵥ w = 0 →
      w ≠ 0 →
      v ᵥ* jacobian P (dfe P) (betaStar P) = 0 →
      v ⬝ᵥ w = 1 →
      (∃ q : Polynomial ℝ,
        Matrix.charpoly (jacobian P (dfe P) (betaStar P)) = Polynomial.X * q ∧
        Polynomial.eval 0 q ≠ 0) →
      (∀ μ_ : ℂ, μ_ ∈ spectrum ℂ
          ((jacobian P (dfe P) (betaStar P)).map (algebraMap ℝ ℂ)) →
        μ_ = 0 ∨ μ_.re < 0) →
      0 < bifurcA P v w (dfe P) (betaStar P) →
      0 < bifurcB P v w (dfe P) (betaStar P) →
      lambdaCrit P < P.lam →
      (∀ᶠ b₀ in 𝓝[<] (betaStar P),
        r0Closed P (transRate P b₀) < 1 ∧
        IsLocallyAsymptoticallyStable (fun x => field P x b₀) (dfe P))
      ∧ (∃ e : ℝ → (Fin 6 → ℝ),
        Tendsto e (𝓝[<] (betaStar P)) (𝓝 (dfe P)) ∧
        ∀ᶠ b₀ in 𝓝[<] (betaStar P),
          e b₀ ≠ dfe P ∧ (∀ k, 0 ≤ e b₀ k) ∧
          0 < e b₀ 2 ∧ 0 < e b₀ 3 ∧ 0 < e b₀ 4 ∧ 0 < e b₀ 5 ∧
          field P (e b₀) b₀ = 0 ∧
          ¬ IsLyapunovStable (fun x => field P x b₀) (e b₀))
      ∧ (∀ᶠ b₀ in 𝓝[>] (betaStar P),
        1 < r0Closed P (transRate P b₀) ∧
        ¬ IsLyapunovStable (fun x => field P x b₀) (dfe P))

end WantedExt.Biology.BlackSigatokaBackwardBifurcationWanted
