/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import MathlibExt.Dynamics.DelayEquilibriumStability
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.Polynomial
import MathlibExt.Analysis.Control.Barbalat
import MathlibExt.Analysis.ODE.ScalarDelayCharacteristic

/-!
# Threshold dynamics of an SVQI model with memory-driven isolation and vaccination

Bouziane, Bercisse, Chekroun and Girel split a population into susceptible `S`, vaccinated `V`,
isolated `Q` and infectious `I` individuals. Isolation, vaccination and the return from isolation
respond to the memory `(f * I)(t) = ∫₀^τ f(s) I(t - s) ds` of past prevalence through the rates
`q₁ (f * I)`, `q₂ (f * I)` and `δ / (1 + α (f * I))`:

  `S' = b - β S I - q₁ (f * I) S - q₂ (f * I) S - μ S + δ / (1 + α (f * I)) Q + ρ V`,
  `V' = q₂ (f * I) S + λ Q - (ρ + μ) V`,
  `Q' = q₁ (f * I) S - δ / (1 + α (f * I)) Q - σ β Q I - (λ + μ) Q`,
  `I' = β S I + σ β Q I - (γ + μ) I`,

with basic reproduction number `R₀ = b β / (μ (γ + μ))`. A solution (`IsSolution`) is continuous
on `[-τ, ∞)` and has the right derivative given by the system at every `t ≥ 0`.

## Main definitions

* `Params`, `Params.Admissible`, `memory`, `IsMemoryKernel`, `field`, `IsSolution`: the model.
* `reproductionNumber`, `dfe`, `IsEquilibrium`, `IsEndemicEquilibrium`, `endemicCubic`,
  `endemicState`: `R₀`, the disease-free state, equilibria, the cubic `A` and the endemic state
  with a given prevalence.
* `feasibleRegion`, `lyapunov`: the region `Γ` and the Lyapunov function of Theorem 4.
* `uniformKernel`, `CharCoeffs`, `charFun`, `crossingFun`: the uniform kernel, the characteristic
  function of a linearization with that kernel and the function `K`.
* `threeEquilibriaParams`, `twoEquilibriaParams`: the parameters of Fig. 4, and parameters with
  two endemic equilibria, as in Fig. 3.

## Main results

For admissible parameters and a memory kernel `f` with window `τ`:

* `eq_dfe_of_isEquilibrium`, `isEquilibrium_dfe`: `E⁰ = (b / μ, 0, 0, 0)` is the only equilibrium
  with `I = 0`.
* `eq_endemicState`, `isEquilibrium_endemicState_iff`, `setOf_isEndemicEquilibrium`: the
  equilibria with `I > 0` are the endemic states at the positive roots of `A`.
* `exists_isEndemicEquilibrium_iff`: an endemic equilibrium exists iff `R₀ > 1`;
  `encard_setOf_isEndemicEquilibrium_le_three`: there are at most three;
  `existsUnique_isEndemicEquilibrium_of_σ_eq_zero`: exactly one when `σ = 0` and `R₀ > 1`;
  `encard_setOf_isEndemicEquilibrium_twoEquilibriaParams`: exactly two for `twoEquilibriaParams`,
  whose `A` has a double root;
  `encard_setOf_isEndemicEquilibrium_threeEquilibriaParams`: exactly three for the parameters of
  Fig. 4.
* `IsSolution.nonneg`, `IsSolution.mapsTo_feasibleRegion`, `IsSolution.total_le_max`: a solution
  with nonnegative history on `[-τ, 0]` stays nonnegative, one with history in `Γ` stays in `Γ`,
  and the total population of a solution with `I(0) ≥ 0` is at most `max (N(0)) (b / μ)` at
  every `t ≥ 0`.
* `isLyapunovStable_dfe`, `IsSolution.tendsto_dfe`, `isLocallyAsymptoticallyStable_dfe`: for
  `R₀ ≤ 1`, `E⁰` is Lyapunov stable and attracts every solution with nonnegative history on
  `[-τ, 0]`.
* `exists_escape_of_one_lt`, `not_isLyapunovStable_dfe`: for `R₀ > 1`, solutions with `I(0) > 0`
  leave a fixed neighborhood of `E⁰`, and `E⁰` is not Lyapunov stable once nonnegative constant
  histories extend to solutions.
* `integral_uniformKernel_mul_cexp`: the Laplace transform of the uniform kernel;
  `crossingFun_eq_zero_iff`: for `w, L > 0` with `P₂(i w) ≠ 0`, `K(w²) = 0` iff there is
  `T* > 0` such that, for `T > 0`, `i w` is a root exactly when `T = T* + 2 n π / w` with
  `n ∈ ℕ`; `charFun_conj`: the characteristic function commutes with conjugation;
  `crossingFun_eq_zero_iff_pair`: the same for the pair `± i w`.

## Implementation notes

States are vectors `Fin 4 → ℝ` with indices `0, 1, 2, 3` for `S, V, Q, I`, carrying the sup
distance; the stability notions of `MathlibExt.Dynamics.DelayEquilibriumStability` compare a
history with an equilibrium at every `s ≤ 0`. The memory integrates over `[0, τ]`, the source's
kernel being supported there. The characteristic function is stated for arbitrary real
coefficients. Existence and uniqueness of solutions (Theorem 1), the stability of the endemic
equilibrium (Proposition 5 and Theorem 6), the form of the characteristic function of the
linearization at an endemic equilibrium and the crossing direction (Proposition 8) are not proved
here.

## References

* M. Bouziane, S. Bercisse, A. Chekroun and S. Girel, *How delay, isolation and vaccination shape
  epidemic waves: a bifurcation approach in mathematical epidemiology*, arXiv:2603.24107v1 (2026),
  Sections 2–4 and 6, Theorems 1–4, Proposition 7 and Figs. 3 and 4; published in J. Appl. Math.
  Comput. 72 (2026), no. 3, 112.
-/

@[expose] public section

open Real Set Filter MeasureTheory Polynomial
open scoped Topology
open MathlibExt.Analysis.ODE.ScalarDelayCharacteristic
  (le_of_hasDerivWithinAt_le eventually_le_of_hasDerivWithinAt_le)

namespace Domains.Biology.Epidemiology.MemoryDrivenSVQI

/-- **Parameters of the SVQI model with memory-driven isolation and vaccination.** Recruitment `b`,
transmission `β`, natural death `μ`, recovery `γ`, waning of vaccine protection `ρ`, transfer `λ`
from isolation to vaccination (the field `lam`, since `λ` is a Lean keyword), imperfection `σ` of
isolation, sensitivities `q₁`, `q₂` of isolation and vaccination to the memory, maximal return rate
`δ` from isolation and its damping `α`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, assumptions (A1)–(A3). -/
structure Params where
  b : ℝ
  β : ℝ
  μ : ℝ
  γ : ℝ
  ρ : ℝ
  lam : ℝ
  σ : ℝ
  q₁ : ℝ
  q₂ : ℝ
  δ : ℝ
  α : ℝ

/-- **Standing assumptions on the SVQI parameters.** `b, β, μ, γ, ρ, λ, q₁, q₂, δ, α > 0` and
`0 ≤ σ < 1`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, assumptions (A1)–(A3). -/
structure Params.Admissible (P : Params) : Prop where
  b_pos : 0 < P.b
  β_pos : 0 < P.β
  μ_pos : 0 < P.μ
  γ_pos : 0 < P.γ
  ρ_pos : 0 < P.ρ
  lam_pos : 0 < P.lam
  σ_nonneg : 0 ≤ P.σ
  σ_lt_one : P.σ < 1
  q₁_pos : 0 < P.q₁
  q₂_pos : 0 < P.q₂
  δ_pos : 0 < P.δ
  α_pos : 0 < P.α

/-- **Memory of the infection history.** `(f * y)(t) = ∫₀^τ f(s) y(t - s) ds`, the history of `y`
weighted by the kernel `f` over the window `[0, τ]`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, the notation `f * I` and assumption
(A4). -/
noncomputable def memory (f : ℝ → ℝ) (τ : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..τ, f s * y (t - s)

/-- **Memory kernel with window `τ`.** `f(s) ≥ 0` for every `s` between `0` and `τ`, and
`∫₀^τ f(s) ds = 1`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, assumption (A4). -/
structure IsMemoryKernel (f : ℝ → ℝ) (τ : ℝ) : Prop where
  nonneg : ∀ s ∈ uIcc 0 τ, 0 ≤ f s
  integral_eq_one : ∫ s in (0 : ℝ)..τ, f s = 1

/-- **Vector field of the SVQI model.** For a memory value `m` and a state `x = (S, V, Q, I)`
(indices `0, 1, 2, 3`), with isolation rate `q₁ m`, vaccination rate `q₂ m` and return rate
`h = δ / (1 + α m)`: `S' = b - β S I - q₁ m S - q₂ m S - μ S + h Q + ρ V`,
`V' = q₂ m S + λ Q - (ρ + μ) V`, `Q' = q₁ m S - h Q - σ β Q I - (λ + μ) Q` and
`I' = β S I + σ β Q I - (γ + μ) I`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, system (1) with the rates of (A3). -/
noncomputable def field (P : Params) (m : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![P.b - P.β * x 0 * x 3 - P.q₁ * m * x 0 - P.q₂ * m * x 0 - P.μ * x 0 +
      P.δ / (1 + P.α * m) * x 2 + P.ρ * x 1,
    P.q₂ * m * x 0 + P.lam * x 2 - (P.ρ + P.μ) * x 1,
    P.q₁ * m * x 0 - P.δ / (1 + P.α * m) * x 2 - P.σ * P.β * x 2 * x 3 -
      (P.lam + P.μ) * x 2,
    P.β * x 0 * x 3 + P.σ * P.β * x 2 * x 3 - (P.γ + P.μ) * x 3]

/-- **Solutions of the SVQI delay system.** `u` is continuous on `[-τ, ∞)` and at every `t ≥ 0` has
the right derivative `field P m (u t)`, where `m = (f * I)(t)` is the memory of its `I`-component
`I = fun s => u s 3`. Its values on `[-τ, 0]` form the initial history.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, system (1) with an initial history on
`[-τ, 0]`. -/
structure IsSolution (P : Params) (f : ℝ → ℝ) (τ : ℝ) (u : ℝ → Fin 4 → ℝ) : Prop where
  continuousOn : ContinuousOn u (Ici (-τ))
  hasDerivWithinAt : ∀ t, 0 ≤ t →
    HasDerivWithinAt u (field P (memory f τ (fun s => u s 3) t) (u t)) (Ici t) t

/-- **Basic reproduction number of the SVQI model.** `R₀ = b β / (μ (γ + μ))`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3. -/
noncomputable def reproductionNumber (P : Params) : ℝ := P.b * P.β / (P.μ * (P.γ + P.μ))

/-- **Disease-free state of the SVQI model.** `E⁰ = (b / μ, 0, 0, 0)`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, Theorem 2. -/
noncomputable def dfe (P : Params) : Fin 4 → ℝ := ![P.b / P.μ, 0, 0, 0]

/-- **Equilibria of the SVQI model.** `field P (x 3) x = 0`: the field vanishes at `x` when the
memory takes the value `x 3` of the prevalence.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, system (2). -/
def IsEquilibrium (P : Params) (x : Fin 4 → ℝ) : Prop := field P (x 3) x = 0

/-- **Endemic equilibria of the SVQI model.** Equilibria with positive prevalence `x 3 > 0`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, Theorem 2. -/
def IsEndemicEquilibrium (P : Params) (x : Fin 4 → ℝ) : Prop :=
  IsEquilibrium P x ∧ 0 < x 3

/-- **Endemic cubic of the SVQI model.** `A(x) = d₃ x³ + d₂ x² + d₁ x + d₀` with
`d₃ = -α σ β (β (ρ + μ) + q₁ (ρ + μ) + μ q₂)`,
`d₂ = (ρ + μ) e₂ - α μ q₂ (λ + μ) - α μ λ q₁ - μ σ β q₂`,
`e₂ = α σ μ q₁ R₀ + α σ β μ (R₀ - 1) - α β (λ + μ) - α μ q₁ - σ β² - σ β q₁`,
`d₁ = (ρ + μ) e₁ - μ q₂ (λ + μ) - μ λ q₁ - δ q₂ μ`,
`e₁ = (σ β μ + α λ μ + α μ²) (R₀ - 1) + σ μ q₁ R₀ - β (λ + μ) - μ q₁ - β δ` and
`d₀ = μ (ρ + μ) (μ + λ + δ) (R₀ - 1)`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, the polynomial `A` after (3). -/
noncomputable def endemicCubic (P : Params) : ℝ[X] :=
  C (-P.α * P.σ * P.β * (P.β * (P.ρ + P.μ) + P.q₁ * (P.ρ + P.μ) + P.μ * P.q₂)) * X ^ 3 +
  C ((P.ρ + P.μ) * (P.α * P.σ * P.μ * P.q₁ * reproductionNumber P +
      P.α * P.σ * P.β * P.μ * (reproductionNumber P - 1) - P.α * P.β * (P.lam + P.μ) -
      P.α * P.μ * P.q₁ - P.σ * P.β ^ 2 - P.σ * P.β * P.q₁) -
    P.α * P.μ * P.q₂ * (P.lam + P.μ) - P.α * P.μ * P.lam * P.q₁ - P.μ * P.σ * P.β * P.q₂) *
    X ^ 2 +
  C ((P.ρ + P.μ) * ((P.σ * P.β * P.μ + P.α * P.lam * P.μ + P.α * P.μ ^ 2) *
      (reproductionNumber P - 1) + P.σ * P.μ * P.q₁ * reproductionNumber P -
      P.β * (P.lam + P.μ) - P.μ * P.q₁ - P.β * P.δ) -
    P.μ * P.q₂ * (P.lam + P.μ) - P.μ * P.lam * P.q₁ - P.δ * P.q₂ * P.μ) * X +
  C (P.μ * (P.ρ + P.μ) * (P.μ + P.lam + P.δ) * (reproductionNumber P - 1))

/-- **Endemic state with prevalence `I`.** With `D = (1 + α I) (σ β I + λ + μ) + δ` and
`E = (1 + α I) (σ q₁ I + σ β I + λ + μ) + δ`: `S = b D / (μ R₀ E)`,
`V = (b q₂ D I + λ q₁ b (1 + α I) I) / (μ R₀ (ρ + μ) E)`, `Q = b q₁ (1 + α I) I / (μ R₀ E)` and
prevalence `I` (with Lean's `x / 0 = 0`).

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, the expressions of `S̄`, `Q̄` and
`V̄`. -/
noncomputable def endemicState (P : Params) (I : ℝ) : Fin 4 → ℝ :=
  ![P.b * ((1 + P.α * I) * (P.σ * P.β * I + (P.lam + P.μ)) + P.δ) /
      (P.μ * reproductionNumber P *
        ((1 + P.α * I) * (P.σ * P.q₁ * I + P.σ * P.β * I + (P.lam + P.μ)) + P.δ)),
    (P.b * P.q₂ * ((1 + P.α * I) * (I * P.σ * P.β + (P.lam + P.μ)) + P.δ) * I +
        P.lam * P.q₁ * P.b * (1 + P.α * I) * I) /
      (P.μ * reproductionNumber P * (P.ρ + P.μ) *
        ((1 + P.α * I) * (P.σ * P.q₁ * I + P.σ * P.β * I + (P.lam + P.μ)) + P.δ)),
    P.b * P.q₁ * (1 + P.α * I) * I /
      (P.μ * reproductionNumber P *
        ((1 + P.α * I) * (P.σ * P.q₁ * I + P.σ * P.β * I + (P.lam + P.μ)) + P.δ)),
    I]

section Equilibria

variable {P : Params}

/-- **The disease-free state is an equilibrium.** For admissible parameters, `E⁰` is an equilibrium
of the SVQI model.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, Theorem 2. -/
theorem isEquilibrium_dfe (hP : P.Admissible) : IsEquilibrium P (dfe P) := by
  have hμ := hP.μ_pos.ne'
  funext i
  fin_cases i <;> simp [field, dfe]
  field_simp
  ring

/-- **Uniqueness of the disease-free equilibrium.** For admissible parameters, an equilibrium with
`I = 0` is `E⁰`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, Theorem 2. -/
theorem eq_dfe_of_isEquilibrium (hP : P.Admissible) {x : Fin 4 → ℝ} (hx : IsEquilibrium P x)
    (hI : x 3 = 0) : x = dfe P := by
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  have h2 := congrFun hx 2
  simp only [field, hI, Matrix.cons_val, Pi.zero_apply, mul_zero, zero_mul,
    sub_zero, add_zero, div_one] at h0 h1 h2
  have hQ : x 2 = 0 := by
    have h : (P.δ + P.lam + P.μ) * x 2 = 0 := by linarith
    have hpos : 0 < P.δ + P.lam + P.μ := by linarith [hP.δ_pos, hP.lam_pos, hP.μ_pos]
    exact (mul_eq_zero.1 h).resolve_left hpos.ne'
  have hV : x 1 = 0 := by
    have h : (P.ρ + P.μ) * x 1 = 0 := by rw [hQ] at h1; linarith
    have hpos : 0 < P.ρ + P.μ := by linarith [hP.ρ_pos, hP.μ_pos]
    exact (mul_eq_zero.1 h).resolve_left hpos.ne'
  have hS : x 0 = P.b / P.μ := by
    have hμ := hP.μ_pos.ne'
    rw [hQ, hV] at h0
    field_simp
    linarith
  funext i
  fin_cases i <;> simp [dfe, hS, hV, hQ, hI]

/-- **The reproduction number as a next-generation number.** For admissible parameters,
`R₀ = β S⁰ / (γ + μ)`, with `S⁰ = b / μ` the susceptible component of `E⁰`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, the next-generation computation
`F V⁻¹`. -/
theorem reproductionNumber_eq (hP : P.Admissible) :
    reproductionNumber P = P.β * dfe P 0 / (P.γ + P.μ) := by
  have := hP.μ_pos.ne'
  simp only [reproductionNumber, dfe, Matrix.cons_val_zero]
  field_simp

private theorem mu_mul_R0 (hP : P.Admissible) :
    P.μ * reproductionNumber P = P.b * P.β / (P.γ + P.μ) := by
  have h1 := hP.μ_pos.ne'
  have h2 : P.γ + P.μ ≠ 0 := by linarith [hP.γ_pos, hP.μ_pos]
  unfold reproductionNumber
  field_simp

private theorem D_pos (hP : P.Admissible) {I : ℝ} (hI : 0 ≤ I) :
    0 < (1 + P.α * I) * (P.σ * P.β * I + (P.lam + P.μ)) + P.δ := by
  have := hP.α_pos; have := hP.σ_nonneg; have := hP.β_pos; have := hP.lam_pos
  have := hP.μ_pos; have := hP.δ_pos
  positivity

private theorem E_pos (hP : P.Admissible) {I : ℝ} (hI : 0 ≤ I) :
    0 < (1 + P.α * I) * (P.σ * P.q₁ * I + P.σ * P.β * I + (P.lam + P.μ)) + P.δ := by
  have := hP.α_pos; have := hP.σ_nonneg; have := hP.β_pos; have := hP.lam_pos
  have := hP.μ_pos; have := hP.δ_pos; have := hP.q₁_pos
  positivity

/-- **The endemic cubic clears the equilibrium denominators.** For admissible parameters and every
`I`, `(γ + μ) A(I) = (b - (μ + γ) I) β (ρ + μ) E - μ (γ + μ) H` with
`H = (ρ + μ + λ) q₁ I (1 + α I) + (ρ + μ) D + q₂ I D`, `D` and `E` as in `endemicState`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, (3) and the polynomial `A`. -/
theorem endemicCubic_eval (hP : P.Admissible) (I : ℝ) :
    (P.γ + P.μ) * (endemicCubic P).eval I =
      (P.b - (P.μ + P.γ) * I) * P.β * (P.ρ + P.μ) *
          ((1 + P.α * I) * (P.σ * P.q₁ * I + P.σ * P.β * I + (P.lam + P.μ)) + P.δ) -
        P.μ * (P.γ + P.μ) * ((P.ρ + P.μ + P.lam) * P.q₁ * I * (1 + P.α * I) +
          (P.ρ + P.μ) * ((1 + P.α * I) * (P.σ * P.β * I + (P.lam + P.μ)) + P.δ) +
          P.q₂ * I * ((1 + P.α * I) * (P.σ * P.β * I + (P.lam + P.μ)) + P.δ)) := by
  have h1 := hP.μ_pos.ne'
  have h2 : P.γ + P.μ ≠ 0 := by linarith [hP.γ_pos, hP.μ_pos]
  simp only [endemicCubic, reproductionNumber, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  field_simp
  ring

private theorem endemicState_identities (hP : P.Admissible) {I : ℝ} (hI : 0 ≤ I) :
    endemicState P I 0 * (P.β *
        ((1 + P.α * I) * (P.σ * P.q₁ * I + P.σ * P.β * I + (P.lam + P.μ)) + P.δ)) =
      (P.γ + P.μ) * ((1 + P.α * I) * (P.σ * P.β * I + (P.lam + P.μ)) + P.δ) ∧
    endemicState P I 2 * (P.β *
        ((1 + P.α * I) * (P.σ * P.q₁ * I + P.σ * P.β * I + (P.lam + P.μ)) + P.δ)) =
      (P.γ + P.μ) * (P.q₁ * (1 + P.α * I) * I) ∧
    endemicState P I 1 * (P.ρ + P.μ) =
      P.q₂ * I * endemicState P I 0 + P.lam * endemicState P I 2 := by
  have hE := E_pos hP hI
  have hb := hP.b_pos.ne'
  have hβ := hP.β_pos.ne'
  have hμ := hP.μ_pos.ne'
  have hγμ : P.γ + P.μ ≠ 0 := by linarith [hP.γ_pos, hP.μ_pos]
  have hρμ : P.ρ + P.μ ≠ 0 := by linarith [hP.ρ_pos, hP.μ_pos]
  have hE0 := hE.ne'
  simp only [endemicState, Matrix.cons_val]
  rw [mu_mul_R0 hP]
  generalize (1 + P.α * I) * (P.σ * P.q₁ * I + P.σ * P.β * I + (P.lam + P.μ)) + P.δ = E at hE0 ⊢
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · field_simp

/-- **Endemic states are positive.** For admissible parameters and `I > 0`, every component of
`endemicState P I` is positive.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, the expressions of `S̄`, `Q̄` and
`V̄`. -/
theorem endemicState_pos (hP : P.Admissible) {I : ℝ} (hI : 0 < I) (i : Fin 4) :
    0 < endemicState P I i := by
  have hE := E_pos hP hI.le
  have hD := D_pos hP hI.le
  obtain ⟨h0, h2, h1⟩ := endemicState_identities hP hI.le
  have hβ := hP.β_pos
  have hγμ : 0 < P.γ + P.μ := by linarith [hP.γ_pos, hP.μ_pos]
  have hρμ : 0 < P.ρ + P.μ := by linarith [hP.ρ_pos, hP.μ_pos]
  have hS : 0 < endemicState P I 0 := by
    have : 0 < endemicState P I 0 * (P.β *
        ((1 + P.α * I) * (P.σ * P.q₁ * I + P.σ * P.β * I + (P.lam + P.μ)) + P.δ)) := by
      rw [h0]; positivity
    exact pos_of_mul_pos_left this (by positivity)
  have hQ : 0 < endemicState P I 2 := by
    have := hP.α_pos; have := hP.q₁_pos
    have : 0 < endemicState P I 2 * (P.β *
        ((1 + P.α * I) * (P.σ * P.q₁ * I + P.σ * P.β * I + (P.lam + P.μ)) + P.δ)) := by
      rw [h2]; positivity
    exact pos_of_mul_pos_left this (by positivity)
  fin_cases i
  · exact hS
  · have := hP.q₂_pos; have := hP.lam_pos
    have : 0 < endemicState P I 1 * (P.ρ + P.μ) := by rw [h1]; positivity
    exact pos_of_mul_pos_left this hρμ.le
  · exact hQ
  · simpa [endemicState] using hI

/-- **Equilibria with positive prevalence are endemic states.** For admissible parameters, an
equilibrium `x` with `x 3 > 0` equals `endemicState P (x 3)`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, the derivation of `S̄`, `Q̄` and `V̄`
from (2). -/
theorem eq_endemicState (hP : P.Admissible) {x : Fin 4 → ℝ} (hx : IsEquilibrium P x)
    (hI : 0 < x 3) : x = endemicState P (x 3) := by
  set I := x 3 with hIdef
  have h1 := congrFun hx 1
  have h2 := congrFun hx 2
  have h3 := congrFun hx 3
  simp only [field, Matrix.cons_val, Pi.zero_apply] at h1 h2 h3
  rw [← hIdef] at h1 h2 h3
  have hα : 1 + P.α * I ≠ 0 := by have := hP.α_pos; positivity
  have hh : P.δ / (1 + P.α * I) * (1 + P.α * I) = P.δ := div_mul_cancel₀ _ hα
  have e3 : P.β * x 0 + P.σ * P.β * x 2 - (P.γ + P.μ) = 0 := by
    have : I * (P.β * x 0 + P.σ * P.β * x 2 - (P.γ + P.μ)) = 0 := by linear_combination h3
    exact (mul_eq_zero.1 this).resolve_left hI.ne'
  have e2 : P.q₁ * I * (1 + P.α * I) * x 0 -
      ((1 + P.α * I) * (P.σ * P.β * I + (P.lam + P.μ)) + P.δ) * x 2 = 0 := by
    linear_combination (1 + P.α * I) * h2 + x 2 * hh
  obtain ⟨s0, s2, s1⟩ := endemicState_identities hP hI.le
  have hE := E_pos hP hI.le
  have hβ := hP.β_pos
  have hρμ : 0 < P.ρ + P.μ := by linarith [hP.ρ_pos, hP.μ_pos]
  have hk : (P.β * ((1 + P.α * I) * (P.σ * P.q₁ * I + P.σ * P.β * I + (P.lam + P.μ)) +
      P.δ)) ≠ 0 := by positivity
  have hS : x 0 = endemicState P I 0 := by
    apply mul_right_cancel₀ hk
    rw [s0]
    linear_combination ((1 + P.α * I) * (P.σ * P.β * I + (P.lam + P.μ)) + P.δ) * e3 +
      P.σ * P.β * e2
  have hQ : x 2 = endemicState P I 2 := by
    apply mul_right_cancel₀ hk
    rw [s2]
    linear_combination (P.q₁ * I * (1 + P.α * I)) * e3 - P.β * e2
  have hV : x 1 = endemicState P I 1 := by
    apply mul_right_cancel₀ hρμ.ne'
    rw [s1, ← hS, ← hQ]
    linear_combination -h1
  funext i
  fin_cases i
  · exact hS
  · exact hV
  · exact hQ
  · simp [endemicState, I]

/-- **Endemic equilibria are the positive roots of the cubic.** For admissible parameters and
`I > 0`, `endemicState P I` is an equilibrium iff `A(I) = 0`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, (3) rewritten as `A(I) = 0`. -/
theorem isEquilibrium_endemicState_iff (hP : P.Admissible) {I : ℝ} (hI : 0 < I) :
    IsEquilibrium P (endemicState P I) ↔ (endemicCubic P).eval I = 0 := by
  obtain ⟨s0, s2, s1⟩ := endemicState_identities hP hI.le
  have hE := E_pos hP hI.le
  have hβ := hP.β_pos
  have hα : 0 < 1 + P.α * I := by have := hP.α_pos; positivity
  have hγμ : 0 < P.γ + P.μ := by linarith [hP.γ_pos, hP.μ_pos]
  have hρμ : 0 < P.ρ + P.μ := by linarith [hP.ρ_pos, hP.μ_pos]
  have h3I : endemicState P I 3 = I := by simp [endemicState]
  have hh : P.δ / (1 + P.α * I) * (1 + P.α * I) = P.δ := div_mul_cancel₀ _ hα.ne'
  rw [IsEquilibrium, h3I]
  generalize endemicState P I = x at s0 s2 s1 h3I ⊢
  set D := (1 + P.α * I) * (P.σ * P.β * I + (P.lam + P.μ)) + P.δ with hD
  set E := (1 + P.α * I) * (P.σ * P.q₁ * I + P.σ * P.β * I + (P.lam + P.μ)) + P.δ with hE'
  have hEβ : P.β * E ≠ 0 := by positivity
  have f3 : P.β * x 0 + P.σ * P.β * x 2 = P.γ + P.μ := by
    apply mul_right_cancel₀ hEβ
    linear_combination P.β * s0 + P.σ * P.β * s2
  have c3 : field P I x 3 = 0 := by
    simp only [field, Matrix.cons_val, h3I]
    linear_combination I * f3
  have c2 : field P I x 2 = 0 := by
    have : field P I x 2 * ((1 + P.α * I) * (P.β * E)) = 0 := by
      simp only [field, Matrix.cons_val, h3I]
      linear_combination (P.q₁ * I * (1 + P.α * I)) * s0 - D * s2 - x 2 * (P.β * E) * hh
    exact (mul_eq_zero.1 this).resolve_right (by positivity)
  have c1 : field P I x 1 = 0 := by
    simp only [field, Matrix.cons_val]
    linear_combination -s1
  have hsum : field P I x 0 = P.b - P.μ * (x 0 + x 1 + x 2) - (P.μ + P.γ) * I := by
    have c1' := c1
    have c2' := c2
    have c3' := c3
    simp only [field, Matrix.cons_val, h3I] at c1' c2' c3' ⊢
    linear_combination -c1' - c2' - c3'
  have c0 : field P I x 0 * (P.β * (P.ρ + P.μ) * E) = (P.γ + P.μ) * (endemicCubic P).eval I := by
    rw [endemicCubic_eval hP I, hsum]
    linear_combination (-(P.μ * (P.ρ + P.μ)) - P.μ * P.q₂ * I) * s0 +
      (-(P.μ * (P.ρ + P.μ)) - P.μ * P.lam) * s2 + (-(P.μ * P.β * E)) * s1
  constructor
  · intro h
    have h0 := congrFun h 0
    simp only [Pi.zero_apply] at h0
    rw [h0, zero_mul] at c0
    exact ((mul_eq_zero.1 c0.symm).resolve_left hγμ.ne')
  · intro h
    have h0 : field P I x 0 = 0 := by
      rw [h, mul_zero] at c0
      exact (mul_eq_zero.1 c0).resolve_right (by positivity)
    funext i
    fin_cases i
    · exact h0
    · exact c1
    · exact c2
    · exact c3

private theorem endemicCubic_eval_zero (hP : P.Admissible) :
    (P.γ + P.μ) * (endemicCubic P).eval 0 =
      (P.ρ + P.μ) * (P.lam + P.μ + P.δ) * (P.b * P.β - P.μ * (P.γ + P.μ)) := by
  rw [endemicCubic_eval hP 0]
  ring

private theorem one_lt_iff (hP : P.Admissible) :
    1 < reproductionNumber P ↔ P.μ * (P.γ + P.μ) < P.b * P.β := by
  have : 0 < P.μ * (P.γ + P.μ) := by have := hP.μ_pos; have := hP.γ_pos; positivity
  rw [reproductionNumber, one_lt_div this]

/-- **No endemic equilibrium below the threshold.** For admissible parameters, the existence of an
endemic equilibrium forces `R₀ > 1`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, Theorem 2. -/
theorem one_lt_reproductionNumber_of_isEndemicEquilibrium (hP : P.Admissible) {x : Fin 4 → ℝ}
    (hx : IsEndemicEquilibrium P x) : 1 < reproductionNumber P := by
  obtain ⟨heq, hI⟩ := hx
  have hpos : ∀ i, 0 < x i := fun i => by
    rw [eq_endemicState hP heq hI]; exact endemicState_pos hP hI i
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  have h3 := congrFun heq 3
  simp only [field, Matrix.cons_val, Pi.zero_apply] at h0 h1 h2 h3
  have e3 : P.β * x 0 + P.σ * P.β * x 2 - (P.γ + P.μ) = 0 := by
    have : x 3 * (P.β * x 0 + P.σ * P.β * x 2 - (P.γ + P.μ)) = 0 := by linear_combination h3
    exact (mul_eq_zero.1 this).resolve_left hI.ne'
  have hsum : P.b - P.μ * (x 0 + x 1 + x 2 + x 3) - P.γ * x 3 = 0 := by
    linear_combination h0 + h1 + h2 + h3
  rw [one_lt_iff hP]
  have hσ := hP.σ_lt_one
  have hβ := hP.β_pos
  have hμ := hP.μ_pos
  have h0' := hpos 0; have h1' := hpos 1; have h2' := hpos 2
  have hγ := hP.γ_pos
  nlinarith [mul_pos hβ (mul_pos hμ h1'), mul_pos hβ (mul_pos hμ h2'),
    mul_nonneg (mul_nonneg hβ.le hμ.le) (mul_nonneg (sub_nonneg.2 hσ.le) h2'.le),
    mul_pos hβ (mul_pos (add_pos hμ hγ) hI)]

/-- **An endemic equilibrium exists above the threshold.** For admissible parameters with `R₀ > 1`,
there is an endemic equilibrium.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, Theorem 2. -/
theorem exists_isEndemicEquilibrium_of_one_lt (hP : P.Admissible)
    (hR : 1 < reproductionNumber P) : ∃ x, IsEndemicEquilibrium P x := by
  rw [one_lt_iff hP] at hR
  have hγμ : 0 < P.γ + P.μ := by linarith [hP.γ_pos, hP.μ_pos]
  have hμγ : 0 < P.μ + P.γ := by linarith [hP.γ_pos, hP.μ_pos]
  have hρμ : 0 < P.ρ + P.μ := by linarith [hP.ρ_pos, hP.μ_pos]
  set M := P.b / (P.μ + P.γ) with hM
  have hMpos : 0 < M := div_pos hP.b_pos hμγ
  have hA0 : 0 < (endemicCubic P).eval 0 := by
    have h := endemicCubic_eval_zero hP
    have : 0 < (P.ρ + P.μ) * (P.lam + P.μ + P.δ) * (P.b * P.β - P.μ * (P.γ + P.μ)) := by
      have := hP.lam_pos; have := hP.μ_pos; have := hP.δ_pos
      have : 0 < P.b * P.β - P.μ * (P.γ + P.μ) := by linarith
      positivity
    exact pos_of_mul_pos_right (h ▸ this) hγμ.le
  have hAM : (endemicCubic P).eval M < 0 := by
    have h := endemicCubic_eval hP M
    have hbM : P.b - (P.μ + P.γ) * M = 0 := by rw [hM]; field_simp; ring
    rw [hbM, zero_mul, zero_mul, zero_mul, zero_sub] at h
    have := hP.α_pos; have := hP.σ_nonneg; have := hP.β_pos; have := hP.lam_pos
    have := hP.μ_pos; have := hP.δ_pos; have := hP.q₁_pos; have := hP.q₂_pos
    have hpos : 0 < P.μ * (P.γ + P.μ) * ((P.ρ + P.μ + P.lam) * P.q₁ * M * (1 + P.α * M) +
        (P.ρ + P.μ) * ((1 + P.α * M) * (P.σ * P.β * M + (P.lam + P.μ)) + P.δ) +
        P.q₂ * M * ((1 + P.α * M) * (P.σ * P.β * M + (P.lam + P.μ)) + P.δ)) := by positivity
    nlinarith
  obtain ⟨I, hI, hIroot⟩ := intermediate_value_Ioo' hMpos.le
    (endemicCubic P).continuous.continuousOn ⟨hAM, hA0⟩
  exact ⟨endemicState P I, (isEquilibrium_endemicState_iff hP hI.1).2 hIroot,
    endemicState_pos hP hI.1 3⟩

/-- **Threshold for endemic equilibria.** For admissible parameters, an endemic equilibrium exists
iff `R₀ > 1`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, Theorem 2. -/
theorem exists_isEndemicEquilibrium_iff (hP : P.Admissible) :
    (∃ x, IsEndemicEquilibrium P x) ↔ 1 < reproductionNumber P :=
  ⟨fun ⟨_, hx⟩ => one_lt_reproductionNumber_of_isEndemicEquilibrium hP hx,
    exists_isEndemicEquilibrium_of_one_lt hP⟩

/-- **Endemic equilibria as images of roots.** For admissible parameters, the set of endemic
equilibria is the image under `endemicState P` of the positive roots of `A`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3. -/
theorem setOf_isEndemicEquilibrium (hP : P.Admissible) :
    {x | IsEndemicEquilibrium P x} =
      endemicState P '' {I | 0 < I ∧ (endemicCubic P).eval I = 0} := by
  ext x
  constructor
  · rintro ⟨heq, hI⟩
    refine ⟨x 3, ⟨hI, ?_⟩, (eq_endemicState hP heq hI).symm⟩
    rw [← isEquilibrium_endemicState_iff hP hI, ← eq_endemicState hP heq hI]
    exact heq
  · rintro ⟨I, ⟨hI, hroot⟩, rfl⟩
    exact ⟨(isEquilibrium_endemicState_iff hP hI).2 hroot, endemicState_pos hP hI 3⟩

/-- **At most three endemic equilibria.** For admissible parameters, the set of endemic equilibria
has extended cardinality at most `3`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, Theorem 2. -/
theorem encard_setOf_isEndemicEquilibrium_le_three (hP : P.Admissible) :
    {x | IsEndemicEquilibrium P x}.encard ≤ 3 := by
  by_cases hR : 1 < reproductionNumber P
  · have hA : endemicCubic P ≠ 0 := by
      intro h
      have h0 := endemicCubic_eval_zero hP
      rw [h, eval_zero, mul_zero] at h0
      rw [one_lt_iff hP] at hR
      have := hP.lam_pos; have := hP.μ_pos; have := hP.δ_pos; have := hP.ρ_pos
      have : 0 < (P.ρ + P.μ) * (P.lam + P.μ + P.δ) * (P.b * P.β - P.μ * (P.γ + P.μ)) := by
        have : 0 < P.b * P.β - P.μ * (P.γ + P.μ) := by linarith
        positivity
      linarith
    rw [setOf_isEndemicEquilibrium hP]
    calc (endemicState P '' {I | 0 < I ∧ (endemicCubic P).eval I = 0}).encard
        ≤ {I | 0 < I ∧ (endemicCubic P).eval I = 0}.encard := Set.encard_image_le _ _
      _ ≤ ((endemicCubic P).roots.toFinset : Set ℝ).encard := by
          apply Set.encard_le_encard
          intro I hI
          simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hA, IsRoot.def]
          exact hI.2
      _ = ((endemicCubic P).roots.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ 3 := by
          have h1 := Multiset.toFinset_card_le (endemicCubic P).roots
          have h2 := card_roots' (endemicCubic P)
          have h3 : (endemicCubic P).natDegree ≤ 3 := natDegree_cubic_le
          exact_mod_cast h1.trans (h2.trans h3)
  · have : {x | IsEndemicEquilibrium P x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hx => hR (one_lt_reproductionNumber_of_isEndemicEquilibrium hP hx)
    simp [this]

/-- **Unique endemic equilibrium when isolation is perfect.** For admissible parameters with `σ = 0`
and `R₀ > 1`, there is exactly one endemic equilibrium.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, the remark after Theorem 2 that a
small `σ` gives a unique endemic equilibrium. -/
theorem existsUnique_isEndemicEquilibrium_of_σ_eq_zero (hP : P.Admissible) (hσ : P.σ = 0)
    (hR : 1 < reproductionNumber P) : ∃! x, IsEndemicEquilibrium P x := by
  obtain ⟨x, hx⟩ := exists_isEndemicEquilibrium_of_one_lt hP hR
  refine ⟨x, hx, fun y hy => ?_⟩
  have hxs : x ∈ endemicState P '' {I | 0 < I ∧ (endemicCubic P).eval I = 0} := by
    rw [← setOf_isEndemicEquilibrium hP]; exact hx
  have hys : y ∈ endemicState P '' {I | 0 < I ∧ (endemicCubic P).eval I = 0} := by
    rw [← setOf_isEndemicEquilibrium hP]; exact hy
  obtain ⟨a, ⟨ha, hra⟩, rfl⟩ := hxs
  obtain ⟨c, ⟨hc, hrc⟩, rfl⟩ := hys
  suffices c = a by rw [this]
  have hA0 := endemicCubic_eval_zero hP
  simp only [endemicCubic, hσ, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hra hrc hA0
  rw [one_lt_iff hP] at hR
  set d2 := (P.ρ + P.μ) * (P.α * 0 * P.μ * P.q₁ * reproductionNumber P +
      P.α * 0 * P.β * P.μ * (reproductionNumber P - 1) - P.α * P.β * (P.lam + P.μ) -
      P.α * P.μ * P.q₁ - 0 * P.β ^ 2 - 0 * P.β * P.q₁) -
    P.α * P.μ * P.q₂ * (P.lam + P.μ) - P.α * P.μ * P.lam * P.q₁ - P.μ * 0 * P.β * P.q₂
  have hd2 : d2 < 0 := by
    have := hP.α_pos; have := hP.β_pos; have := hP.lam_pos; have := hP.μ_pos
    have := hP.q₁_pos; have := hP.q₂_pos; have := hP.ρ_pos
    have : 0 < (P.ρ + P.μ) * (P.α * P.β * (P.lam + P.μ) + P.α * P.μ * P.q₁) +
      P.α * P.μ * P.q₂ * (P.lam + P.μ) + P.α * P.μ * P.lam * P.q₁ := by positivity
    simp only [d2]; nlinarith
  set d0 := P.μ * (P.ρ + P.μ) * (P.μ + P.lam + P.δ) * (reproductionNumber P - 1)
  have hd0 : 0 < d0 := by
    have := hP.lam_pos; have := hP.μ_pos; have := hP.δ_pos; have := hP.ρ_pos
    have hR' : 1 < reproductionNumber P := (one_lt_iff hP).2 hR
    have : 0 < reproductionNumber P - 1 := by linarith
    positivity
  set d1 := (P.ρ + P.μ) * ((0 * P.β * P.μ + P.α * P.lam * P.μ + P.α * P.μ ^ 2) *
      (reproductionNumber P - 1) + 0 * P.μ * P.q₁ * reproductionNumber P -
      P.β * (P.lam + P.μ) - P.μ * P.q₁ - P.β * P.δ) -
    P.μ * P.q₂ * (P.lam + P.μ) - P.μ * P.lam * P.q₁ - P.δ * P.q₂ * P.μ
  by_contra hne
  have hsum : d2 * (c + a) + d1 = 0 := by
    have : (c - a) * (d2 * (c + a) + d1) = 0 := by linear_combination hrc - hra
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  have : d0 = d2 * a * c := by linear_combination hra - a * hsum
  nlinarith [mul_pos ha hc]

/-- **Parameters with three endemic equilibria.** `α = 270`, `σ = 1/2`, `β = 1/25`, `μ = 9/200`,
`q₁ = 510`, `q₂ = 30`, `λ = 1/500`, `δ = 140`, `ρ = 1/5`, `b = 13/25` and `γ = 1/10`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, Fig. 4. -/
noncomputable def threeEquilibriaParams : Params where
  b := 13 / 25
  β := 1 / 25
  μ := 9 / 200
  γ := 1 / 10
  ρ := 1 / 5
  lam := 1 / 500
  σ := 1 / 2
  q₁ := 510
  q₂ := 30
  δ := 140
  α := 270

/-- **The three-equilibria parameters are admissible.** `threeEquilibriaParams` satisfies the
standing assumptions.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, Fig. 4. -/
theorem threeEquilibriaParams_admissible : threeEquilibriaParams.Admissible := by
  constructor <;> norm_num [threeEquilibriaParams]

/-- **Reproduction number of the three-equilibria parameters.** For `threeEquilibriaParams`,
`R₀ = 832 / 261`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, Fig. 4. -/
theorem reproductionNumber_threeEquilibriaParams :
    reproductionNumber threeEquilibriaParams = 832 / 261 := by
  norm_num [reproductionNumber, threeEquilibriaParams]

/-- **Three endemic equilibria.** For `threeEquilibriaParams` the set of endemic equilibria has
exactly three elements.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, Fig. 4. -/
theorem encard_setOf_isEndemicEquilibrium_threeEquilibriaParams :
    {x | IsEndemicEquilibrium threeEquilibriaParams x}.encard = 3 := by
  have hP := threeEquilibriaParams_admissible
  have hA : ∀ x, (endemicCubic threeEquilibriaParams).eval x =
      -17051823 / 25000 * x ^ 3 + 25216487983 / 29000000 * x ^ 2 +
        -108364918603 / 580000000 * x + 3918375013 / 1160000000 := by
    intro x
    simp only [endemicCubic, eval_add, eval_mul, eval_C, eval_pow, eval_X,
      reproductionNumber_threeEquilibriaParams]
    norm_num [threeEquilibriaParams]
  have hc := (endemicCubic threeEquilibriaParams).continuous.continuousOn (s := Icc (0 : ℝ) 2)
  have hA0 : 0 < (endemicCubic threeEquilibriaParams).eval 0 := by rw [hA]; norm_num
  have hA1 : (endemicCubic threeEquilibriaParams).eval (1 / 10) < 0 := by rw [hA]; norm_num
  have hA2 : 0 < (endemicCubic threeEquilibriaParams).eval (1 / 2) := by rw [hA]; norm_num
  have hA3 : (endemicCubic threeEquilibriaParams).eval 2 < 0 := by rw [hA]; norm_num
  obtain ⟨r₁, hr₁, h₁⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1 / 10)
    (hc.mono (Icc_subset_Icc le_rfl (by norm_num))) ⟨hA1, hA0⟩
  obtain ⟨r₂, hr₂, h₂⟩ := intermediate_value_Ioo (by norm_num : (1 / 10 : ℝ) ≤ 1 / 2)
    (hc.mono (Icc_subset_Icc (by norm_num) (by norm_num))) ⟨hA1, hA2⟩
  obtain ⟨r₃, hr₃, h₃⟩ := intermediate_value_Ioo' (by norm_num : (1 / 2 : ℝ) ≤ 2)
    (hc.mono (Icc_subset_Icc (by norm_num) le_rfl)) ⟨hA3, hA2⟩
  have hmem : ∀ r, 0 < r → (endemicCubic threeEquilibriaParams).eval r = 0 →
      endemicState threeEquilibriaParams r ∈ {x | IsEndemicEquilibrium threeEquilibriaParams x} :=
    fun r hr hroot => ⟨(isEquilibrium_endemicState_iff hP hr).2 hroot, endemicState_pos hP hr 3⟩
  have hne : ∀ r r', r ≠ r' →
      endemicState threeEquilibriaParams r ≠ endemicState threeEquilibriaParams r' := by
    intro r r' h e
    exact h (by simpa [endemicState] using congrFun e 3)
  refine le_antisymm (encard_setOf_isEndemicEquilibrium_le_three hP) ?_
  rw [← Set.encard_eq_three.2 ⟨_, _, _, hne r₁ r₂ (by linarith [hr₁.2, hr₂.1]),
    hne r₁ r₃ (by linarith [hr₁.2, hr₃.1]), hne r₂ r₃ (by linarith [hr₂.2, hr₃.1]), rfl⟩]
  apply Set.encard_le_encard
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact hmem r₁ hr₁.1 h₁
  · exact hmem r₂ (by linarith [hr₂.1]) h₂
  · exact hmem r₃ (by linarith [hr₃.1]) h₃

/-- **Parameters with two endemic equilibria.** `b = 27/25`, `β = 1/2`, `μ = 1/10`, `γ = 1/2`,
`ρ = 1/10`, `λ = 1/10`, `σ = 1/2`, `q₁ = 50`, `q₂ = 27`, `δ = 5` and `α = 20`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, Fig. 3, where `A` has one double
and one simple positive root; these parameters are not those of the figure. -/
noncomputable def twoEquilibriaParams : Params where
  b := 27 / 25
  β := 1 / 2
  μ := 1 / 10
  γ := 1 / 2
  ρ := 1 / 10
  lam := 1 / 10
  σ := 1 / 2
  q₁ := 50
  q₂ := 27
  δ := 5
  α := 20

/-- **The two-equilibria parameters are admissible.** `twoEquilibriaParams` satisfies the standing
assumptions.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, Fig. 3. -/
theorem twoEquilibriaParams_admissible : twoEquilibriaParams.Admissible := by
  constructor <;> norm_num [twoEquilibriaParams]

/-- **Reproduction number of the two-equilibria parameters.** For `twoEquilibriaParams`, `R₀ = 9`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, Fig. 3. -/
theorem reproductionNumber_twoEquilibriaParams : reproductionNumber twoEquilibriaParams = 9 := by
  norm_num [reproductionNumber, twoEquilibriaParams]

/-- **The endemic cubic of the two-equilibria parameters.** For `twoEquilibriaParams`,
`A(x) = -64 (x - 1/5)² (x - 13/40)`: `1/5` is a double root and `13/40` a simple one.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, Fig. 3. -/
theorem endemicCubic_twoEquilibriaParams_eval (x : ℝ) :
    (endemicCubic twoEquilibriaParams).eval x = -64 * (x - 1 / 5) ^ 2 * (x - 13 / 40) := by
  simp only [endemicCubic, eval_add, eval_mul, eval_C, eval_pow, eval_X,
    reproductionNumber_twoEquilibriaParams]
  norm_num [twoEquilibriaParams]
  ring

/-- **Two endemic equilibria.** For `twoEquilibriaParams` the set of endemic equilibria has
exactly two elements, the endemic states at `1/5` and at `13/40`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, Fig. 3. -/
theorem encard_setOf_isEndemicEquilibrium_twoEquilibriaParams :
    {x | IsEndemicEquilibrium twoEquilibriaParams x}.encard = 2 := by
  have hP := twoEquilibriaParams_admissible
  have hroots : {I : ℝ | 0 < I ∧ (endemicCubic twoEquilibriaParams).eval I = 0} =
      {1 / 5, 13 / 40} := by
    ext I
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      endemicCubic_twoEquilibriaParams_eval]
    constructor
    · rintro ⟨-, h⟩
      rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · norm_num at h
        · exact Or.inl (by linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 h])
      · exact Or.inr (by linarith)
    · rintro (rfl | rfl) <;> norm_num
  rw [setOf_isEndemicEquilibrium hP, hroots, Set.image_pair]
  refine Set.encard_pair fun e => ?_
  have := congrFun e 3
  norm_num [endemicState] at this

end Equilibria

section Kernel

variable {f : ℝ → ℝ} {τ : ℝ}

/-- **A memory kernel is integrable on its window.** If `f` is a memory kernel with window `τ`, then
`f` is interval integrable on `[0, τ]`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, assumption (A4). -/
theorem IsMemoryKernel.intervalIntegrable (hf : IsMemoryKernel f τ) :
    IntervalIntegrable f volume 0 τ := by
  by_contra h
  have := hf.integral_eq_one
  rw [intervalIntegral.integral_undef h] at this
  norm_num at this

/-- **A memory kernel has a positive window.** If `f` is a memory kernel with window `τ`, then
`τ > 0`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, assumption (A4). -/
theorem IsMemoryKernel.pos (hf : IsMemoryKernel f τ) : 0 < τ := by
  by_contra h
  push Not at h
  have h1 := hf.integral_eq_one
  rw [intervalIntegral.integral_symm] at h1
  have : 0 ≤ ∫ s in τ..0, f s :=
    intervalIntegral.integral_nonneg h fun s hs => hf.nonneg s (by rwa [uIcc_of_ge h])
  linarith

/-- **Memory of a constant history.** For a memory kernel, the memory of the constant `c` is `c` at
every time.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, the use of `∫ f = 1` for constant
solutions. -/
theorem memory_const (hf : IsMemoryKernel f τ) (c t : ℝ) : memory f τ (fun _ => c) t = c := by
  simp [memory, intervalIntegral.integral_mul_const, hf.integral_eq_one]

/-- **Nonnegative histories have nonnegative memory.** For a memory kernel, if `y ≥ 0` on
`[t - τ, t]`, then `(f * y)(t) ≥ 0`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, assumption (A4). -/
theorem memory_nonneg (hf : IsMemoryKernel f τ) {y : ℝ → ℝ} {t : ℝ}
    (hy : ∀ s ∈ Icc (t - τ) t, 0 ≤ y s) : 0 ≤ memory f τ y t := by
  have hτ := hf.pos
  refine intervalIntegral.integral_nonneg hτ.le fun s hs => mul_nonneg ?_ ?_
  · exact hf.nonneg s (by rwa [uIcc_of_le hτ.le])
  · exact hy (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- **Upper bound for the memory.** For a memory kernel, if `y` is continuous on `[t - τ, t]` and
`y ≤ M` there, then `(f * y)(t) ≤ M`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, assumption (A4). -/
theorem memory_le (hf : IsMemoryKernel f τ) {y : ℝ → ℝ} {t M : ℝ}
    (hyc : ContinuousOn y (Icc (t - τ) t)) (hy : ∀ s ∈ Icc (t - τ) t, y s ≤ M) :
    memory f τ y t ≤ M := by
  have hτ := hf.pos
  have hc : ContinuousOn (fun s => y (t - s)) (uIcc 0 τ) := by
    refine hyc.comp (by fun_prop) fun s hs => ?_
    rw [uIcc_of_le hτ.le] at hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hint : IntervalIntegrable (fun s => f s * y (t - s)) volume 0 τ :=
    hf.intervalIntegrable.mul_continuousOn hc
  calc memory f τ y t ≤ ∫ s in (0 : ℝ)..τ, f s * M := by
        refine intervalIntegral.integral_mono_on hτ.le hint
          (hf.intervalIntegrable.mul_const M) fun s hs => ?_
        exact mul_le_mul_of_nonneg_left (hy (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
          (hf.nonneg s (by rwa [uIcc_of_le hτ.le]))
    _ = M := by rw [intervalIntegral.integral_mul_const, hf.integral_eq_one, one_mul]

end Kernel

/-- Gronwall for right derivatives. -/
private theorem le_gronwallBound_of_hasDerivWithinAt {g g' : ℝ → ℝ} {δ K ε a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hd : ∀ x ∈ Ico a b, HasDerivWithinAt g (g' x) (Ici x) x)
    (ha : g a ≤ δ) (bound : ∀ x ∈ Ico a b, g' x ≤ K * g x + ε) :
    ∀ x ∈ Icc a b, g x ≤ gronwallBound δ K ε (x - a) :=
  le_gronwallBound_of_liminf_deriv_right_le hg
    (fun x hx _ hr => ((hd x hx).liminf_right_slope_le hr).mono fun z hz => by
      simpa [slope_def_field, div_eq_inv_mul] using hz) ha bound

private theorem pos_of_deriv_ge {y y' : ℝ → ℝ} {c a b : ℝ} (hab : a ≤ b)
    (hy : ContinuousOn y (Icc a b)) (hd : ∀ x ∈ Ico a b, HasDerivWithinAt y (y' x) (Ici x) x)
    (hbd : ∀ x ∈ Ico a b, -c * y x ≤ y' x) (h0 : 0 < y a) : 0 < y b := by
  have := le_gronwallBound_of_hasDerivWithinAt (g := fun x => -y x) (g' := fun x => -y' x)
    (δ := -y a) (K := -c) (ε := 0) hy.neg (fun x hx => (hd x hx).neg) le_rfl
    (fun x hx => by linarith [hbd x hx]) b ⟨hab, le_rfl⟩
  rw [gronwallBound_ε0] at this
  have : 0 < y a * Real.exp (-c * (b - a)) := by positivity
  linarith

private theorem add_max_sub_mul_exp_le (a c x : ℝ) (hx : 0 ≤ x) :
    c + max (a - c) 0 * Real.exp (-x) ≤ max a c := by
  have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rcases le_total a c with h | h
  · rw [max_eq_right (by linarith : a - c ≤ 0), zero_mul, add_zero]
    exact le_max_right _ _
  · rw [max_eq_left (by linarith : 0 ≤ a - c)]
    have := mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ a - c)
    linarith [le_max_left a c]

section Solutions

variable {P : Params} {f : ℝ → ℝ} {τ : ℝ} {u : ℝ → Fin 4 → ℝ}

/-- **Total population balance.** The four components of the field add up to
`b - μ (S + V + Q + I) - γ I`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, the sum of the equations of (1). -/
theorem field_sum (P : Params) (m : ℝ) (x : Fin 4 → ℝ) :
    field P m x 0 + field P m x 1 + field P m x 2 + field P m x 3 =
      P.b - P.μ * (x 0 + x 1 + x 2 + x 3) - P.γ * x 3 := by
  simp only [field, Matrix.cons_val]
  ring

/-- **Componentwise equations of a solution.** At every `t ≥ 0`, the `i`-th component of a solution
has the right derivative given by the `i`-th component of the field.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, system (1). -/
theorem IsSolution.hasDerivWithinAt_apply (hu : IsSolution P f τ u) (i : Fin 4) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => u s i) (field P (memory f τ (fun s => u s 3) t) (u t) i)
      (Ici t) t :=
  hasDerivWithinAt_pi.1 (hu.hasDerivWithinAt t ht) i

/-- **Components of a solution are continuous.** Every component of a solution is continuous on
`[-τ, ∞)`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, system (1). -/
theorem IsSolution.continuousOn_apply (hu : IsSolution P f τ u) (i : Fin 4) :
    ContinuousOn (fun s => u s i) (Ici (-τ)) :=
  (continuous_apply i).comp_continuousOn hu.continuousOn

private theorem IsSolution.continuousOn_apply_Ici_zero (hf : IsMemoryKernel f τ)
    (hu : IsSolution P f τ u) (i : Fin 4) : ContinuousOn (fun s => u s i) (Ici 0) :=
  (hu.continuousOn_apply i).mono (Ici_subset_Ici.2 (by linarith [hf.pos]))

/-- **Integral formula for the prevalence.** For a memory kernel and a solution,
`I(t) = I(0) exp (∫₀ᵗ (β S + σ β Q - (γ + μ)))` for every `t ≥ 0`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, the positivity of `I` before Theorem
1. -/
theorem IsSolution.infected_eq (hf : IsMemoryKernel f τ) (hu : IsSolution P f τ u) {t : ℝ}
    (ht : 0 ≤ t) :
    u t 3 = u 0 3 *
      Real.exp (∫ s in (0 : ℝ)..t, (P.β * u s 0 + P.σ * P.β * u s 2 - (P.γ + P.μ))) := by
  set g : ℝ → ℝ := fun s => P.β * u (max s 0) 0 + P.σ * P.β * u (max s 0) 2 - (P.γ + P.μ)
    with hg
  have hgc : Continuous g := by
    have h1 : Continuous fun s : ℝ => max s 0 := by fun_prop
    have h0 := (hu.continuousOn_apply_Ici_zero hf 0).comp_continuous h1 fun s => le_max_right _ _
    have h2 := (hu.continuousOn_apply_Ici_zero hf 2).comp_continuous h1 fun s => le_max_right _ _
    exact ((h0.const_smul P.β).add (h2.const_smul (P.σ * P.β))).sub continuous_const
  have hint : ∫ s in (0 : ℝ)..t, (P.β * u s 0 + P.σ * P.β * u s 2 - (P.γ + P.μ)) =
      ∫ s in (0 : ℝ)..t, g s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    simp [hg, max_eq_left hs.1]
  set G : ℝ → ℝ := fun v => ∫ s in (0 : ℝ)..v, g s with hGdef
  have hG : ∀ v, HasDerivAt G (g v) v := fun v => (hgc.integral_hasStrictDerivAt 0 v).hasDerivAt
  set h : ℝ → ℝ := fun v => u v 3 * Real.exp (-G v) with hh
  have hcont : ContinuousOn h (Icc 0 t) :=
    ((hu.continuousOn_apply_Ici_zero hf 3).mono Icc_subset_Ici_self).mul
      (continuous_iff_continuousAt.2 fun v => (hG v).neg.exp.continuousAt).continuousOn
  have hderiv : ∀ v ∈ Ico 0 t, HasDerivWithinAt h 0 (Ici v) v := by
    intro v hv
    have h1 := hu.hasDerivWithinAt_apply 3 hv.1
    have h2 := (hG v).neg.exp
    convert h1.mul h2.hasDerivWithinAt using 1
    simp only [field, Matrix.cons_val, hg, max_eq_left hv.1]
    ring
  have hconst := constant_of_has_deriv_right_zero hcont hderiv t ⟨ht, le_rfl⟩
  simp only [hh, hGdef, intervalIntegral.integral_same, neg_zero, Real.exp_zero,
    mul_one] at hconst
  rw [hint, ← hconst, mul_assoc, ← Real.exp_add]
  simp

/-- **The prevalence stays nonnegative.** For a memory kernel and a solution with `I(0) ≥ 0`,
`I(t) ≥ 0` for every `t ≥ 0`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, the positivity of `I` before Theorem
1. -/
theorem IsSolution.infected_nonneg (hf : IsMemoryKernel f τ) (hu : IsSolution P f τ u)
    (h0 : 0 ≤ u 0 3) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ u t 3 := by
  rw [hu.infected_eq hf ht]; positivity

/-- **The prevalence stays positive.** For a memory kernel and a solution with `I(0) > 0`,
`I(t) > 0` for every `t ≥ 0`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, the positivity of `I` before Theorem
1. -/
theorem IsSolution.infected_pos (hf : IsMemoryKernel f τ) (hu : IsSolution P f τ u)
    (h0 : 0 < u 0 3) {t : ℝ} (ht : 0 ≤ t) : 0 < u t 3 := by
  rw [hu.infected_eq hf ht]; positivity

private theorem IsSolution.hasDerivWithinAt_total (hu : IsSolution P f τ u) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => u s 0 + u s 1 + u s 2 + u s 3)
      (P.b - P.μ * (u t 0 + u t 1 + u t 2 + u t 3) - P.γ * u t 3) (Ici t) t := by
  rw [← field_sum P (memory f τ (fun s => u s 3) t) (u t)]
  exact (((hu.hasDerivWithinAt_apply 0 ht).add (hu.hasDerivWithinAt_apply 1 ht)).add
    (hu.hasDerivWithinAt_apply 2 ht)).add (hu.hasDerivWithinAt_apply 3 ht)

private theorem IsSolution.continuousOn_total (hf : IsMemoryKernel f τ)
    (hu : IsSolution P f τ u) :
    ContinuousOn (fun s => u s 0 + u s 1 + u s 2 + u s 3) (Ici 0) :=
  (((hu.continuousOn_apply_Ici_zero hf 0).add (hu.continuousOn_apply_Ici_zero hf 1)).add
    (hu.continuousOn_apply_Ici_zero hf 2)).add (hu.continuousOn_apply_Ici_zero hf 3)

/-- **Exponential bound on the total population.** For admissible parameters, a memory kernel and a
solution with `I(0) ≥ 0`, the total `N = S + V + Q + I` satisfies
`N(t) ≤ b / μ + (N(0) - b / μ) e^(-μ t)` for every `t ≥ 0`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, the bound before Theorem 1. -/
theorem IsSolution.total_le (hP : P.Admissible) (hf : IsMemoryKernel f τ)
    (hu : IsSolution P f τ u) (h0 : 0 ≤ u 0 3) {t : ℝ} (ht : 0 ≤ t) :
    u t 0 + u t 1 + u t 2 + u t 3 ≤
      P.b / P.μ + (u 0 0 + u 0 1 + u 0 2 + u 0 3 - P.b / P.μ) * Real.exp (-P.μ * t) := by
  have hμ := hP.μ_pos
  have h := le_gronwallBound_of_hasDerivWithinAt
    (g := fun s => u s 0 + u s 1 + u s 2 + u s 3)
    (g' := fun s => P.b - P.μ * (u s 0 + u s 1 + u s 2 + u s 3) - P.γ * u s 3)
    (δ := u 0 0 + u 0 1 + u 0 2 + u 0 3) (K := -P.μ) (ε := P.b)
    ((hu.continuousOn_total hf).mono Icc_subset_Ici_self)
    (fun s hs => hu.hasDerivWithinAt_total hs.1) le_rfl
    (fun s hs => by
      have := hu.infected_nonneg hf h0 hs.1
      have := hP.γ_pos
      nlinarith) t ⟨ht, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 (by linarith)] at h
  dsimp only at h
  rw [sub_zero] at h
  have : (u 0 0 + u 0 1 + u 0 2 + u 0 3) * Real.exp (-P.μ * t) +
      P.b / -P.μ * (Real.exp (-P.μ * t) - 1) =
      P.b / P.μ + (u 0 0 + u 0 1 + u 0 2 + u 0 3 - P.b / P.μ) * Real.exp (-P.μ * t) := by
    field_simp; ring
  linarith

end Solutions

section Positivity

private theorem lower_bound_S {b ρ h δ K c a S V Q E : ℝ} (hb : 0 < b) (hρ : 0 ≤ ρ) (hh0 : 0 ≤ h)
    (hh1 : h ≤ δ) (hE : 0 < E) (hSE : 0 < S + E) (hVE : 0 < V + E) (hQE : 0 < Q + E)
    (ha0 : 0 ≤ a) (hac : a ≤ c) (hK : δ + ρ ≤ K) :
    -c * (S + E) ≤ b - a * S + h * Q + ρ * V + E * K := by
  have e : b - a * S + h * Q + ρ * V + E * K =
      b - a * (S + E) + h * (Q + E) + ρ * (V + E) + E * (a + K - h - ρ) := by ring
  have p1 := mul_nonneg hh0 hQE.le
  have p2 := mul_nonneg hρ hVE.le
  have p3 := mul_nonneg hE.le (show 0 ≤ a + K - h - ρ by linarith)
  have p4 := mul_le_mul_of_nonneg_right hac hSE.le
  rw [e]; linarith

private theorem lower_bound_V {k lam r c S V Q E K : ℝ} (hk : 0 ≤ k) (hlam : 0 ≤ lam)
    (hE : 0 < E) (hSE : 0 < S + E) (hVE : 0 < V + E) (hQE : 0 < Q + E) (hr0 : 0 ≤ r)
    (hrc : r ≤ c) (hK : k + lam ≤ K) :
    -c * (V + E) ≤ k * S + lam * Q - r * V + E * K := by
  have e : k * S + lam * Q - r * V + E * K =
      k * (S + E) + lam * (Q + E) - r * (V + E) + E * (K + r - k - lam) := by ring
  have p1 := mul_nonneg hk hSE.le
  have p2 := mul_nonneg hlam hQE.le
  have p3 := mul_nonneg hE.le (show 0 ≤ K + r - k - lam by linarith)
  have p4 := mul_le_mul_of_nonneg_right hrc hVE.le
  rw [e]; linarith

private theorem lower_bound_Q {k e c S Q E K : ℝ} (hk : 0 ≤ k) (hE : 0 < E) (hSE : 0 < S + E)
    (hQE : 0 < Q + E) (he0 : 0 ≤ e) (hec : e ≤ c) (hK : k ≤ K) :
    -c * (Q + E) ≤ k * S - e * Q + E * K := by
  have eq : k * S - e * Q + E * K = k * (S + E) - e * (Q + E) + E * (K + e - k) := by ring
  have p1 := mul_nonneg hk hSE.le
  have p3 := mul_nonneg hE.le (show 0 ≤ K + e - k by linarith)
  have p4 := mul_le_mul_of_nonneg_right hec hQE.le
  rw [eq]; linarith

variable {P : Params} {f : ℝ → ℝ} {τ : ℝ} {u : ℝ → Fin 4 → ℝ}

/-- **Nonnegativity of solutions.** For admissible parameters and a memory kernel, a solution whose
history is nonnegative on `[-τ, 0]` has nonnegative components at every `t ≥ 0`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, Theorem 1. -/
theorem IsSolution.nonneg (hP : P.Admissible) (hf : IsMemoryKernel f τ)
    (hu : IsSolution P f τ u) (hhist : ∀ s ∈ Icc (-τ) 0, ∀ i, 0 ≤ u s i) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin 4) : 0 ≤ u t i := by
  have hτ := hf.pos
  have h00 : (0 : ℝ) ∈ Icc (-τ) 0 := ⟨by linarith, le_rfl⟩
  have hI : ∀ s, -τ ≤ s → 0 ≤ u s 3 := fun s hs => by
    rcases le_or_gt s 0 with h | h
    · exact hhist s ⟨hs, h⟩ 3
    · exact hu.infected_nonneg hf (hhist 0 h00 3) h.le
  have hm : ∀ s, 0 ≤ s → 0 ≤ memory f τ (fun v => u v 3) s := fun s hs =>
    memory_nonneg hf fun v hv => hI v (by linarith [hv.1])
  suffices key : ∀ T, 0 ≤ T → 0 ≤ u T 0 ∧ 0 ≤ u T 1 ∧ 0 ≤ u T 2 by
    obtain ⟨h0, h1, h2⟩ := key t ht
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact hI t (by linarith)
  intro T hT
  obtain ⟨CI, hCI⟩ := (isCompact_Icc (a := -τ) (b := T)).exists_bound_of_continuousOn
    ((hu.continuousOn_apply 3).mono Icc_subset_Ici_self)
  have hIle : ∀ s ∈ Icc (-τ) T, u s 3 ≤ CI := fun s hs =>
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hCI s hs)
  have hCI0 : 0 ≤ CI := (hI T (by linarith)).trans (hIle T ⟨by linarith, le_rfl⟩)
  have hmle : ∀ s ∈ Icc 0 T, memory f τ (fun v => u v 3) s ≤ CI := fun s hs =>
    memory_le hf ((hu.continuousOn_apply 3).mono fun v hv => by
        simp only [mem_Ici]; linarith [hv.1, hs.1])
      fun v hv => hIle v ⟨by linarith [hv.1, hs.1], by linarith [hv.2, hs.2]⟩
  have hρ := hP.ρ_pos; have hlam := hP.lam_pos; have hδ := hP.δ_pos; have hμ := hP.μ_pos
  have hβ := hP.β_pos; have hσ := hP.σ_nonneg; have hq₁ := hP.q₁_pos; have hq₂ := hP.q₂_pos
  have hb := hP.b_pos; have hα := hP.α_pos
  set K := P.q₁ * CI + P.q₂ * CI + P.ρ + P.lam + P.δ + 1 with hK
  set c := (P.β * CI + (P.q₁ + P.q₂) * CI + P.μ) + (P.ρ + P.μ) +
    (P.δ + P.σ * P.β * CI + P.lam + P.μ) with hc
  have hpert : ∀ ε > 0, ∀ j ∈ ({0, 1, 2} : Finset (Fin 4)),
      0 < u T j + ε * Real.exp (K * T) := by
    intro ε hε
    set y : Fin 4 → ℝ → ℝ := fun j s => u s j + ε * Real.exp (K * s) with hy
    have hyc : ∀ j, ContinuousOn (y j) (Icc 0 T) := fun j =>
      ((hu.continuousOn_apply j).mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.2 (by linarith)))).add (by fun_prop)
    set A := (Icc 0 T ∩ y 0 ⁻¹' Iic 0) ∪ (Icc 0 T ∩ y 1 ⁻¹' Iic 0) ∪
      (Icc 0 T ∩ y 2 ⁻¹' Iic 0) with hA
    have hAc : IsClosed A :=
      (((hyc 0).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).union
        ((hyc 1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)).union
        ((hyc 2).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    have hAsub : A ⊆ Icc 0 T := by
      intro s hs
      rcases hs with (hs | hs) | hs <;> exact hs.1
    have hbdd : BddBelow A := ⟨0, fun s hs => (hAsub hs).1⟩
    have hy0 : ∀ j, 0 < y j 0 := fun j => by
      simp only [hy, mul_zero, Real.exp_zero, mul_one]
      linarith [hhist 0 h00 j]
    -- the derivative of each perturbed component
    have hyd : ∀ j, ∀ s, 0 ≤ s → HasDerivWithinAt (y j)
        (field P (memory f τ (fun v => u v 3) s) (u s) j + ε * (K * Real.exp (K * s)))
        (Ici s) s := by
      intro j s hs
      have h1 := hu.hasDerivWithinAt_apply j hs
      have h2 : HasDerivAt (fun v => ε * Real.exp (K * v)) (ε * (K * Real.exp (K * s))) s := by
        have := ((hasDerivAt_id' s).const_mul K).exp.const_mul ε
        convert this using 1
        ring
      exact h1.add h2.hasDerivWithinAt
    -- lower bounds for the derivatives while the three perturbed components are positive
    have hlow : ∀ s, 0 ≤ s → s ≤ T → 0 < y 0 s → 0 < y 1 s → 0 < y 2 s → ∀ j ∈ ({0, 1, 2} :
        Finset (Fin 4)), -c * y j s ≤
          field P (memory f τ (fun v => u v 3) s) (u s) j + ε * (K * Real.exp (K * s)) := by
      intro s hs0 hsT h0 h1 h2 j hj
      have hIs := hI s (by linarith)
      have hIs' := hIle s ⟨by linarith, hsT⟩
      have hms := hm s hs0
      have hms' := hmle s ⟨hs0, hsT⟩
      set m := memory f τ (fun v => u v 3) s
      have hEpos : 0 < ε * Real.exp (K * s) := by positivity
      have hh0 : 0 ≤ P.δ / (1 + P.α * m) := by positivity
      have hh1 : P.δ / (1 + P.α * m) ≤ P.δ :=
        div_le_self hδ.le (by nlinarith)
      have hrw : ε * (K * Real.exp (K * s)) = ε * Real.exp (K * s) * K := by ring
      have pI := mul_le_mul_of_nonneg_left hIs' hβ.le
      have pm₁ := mul_le_mul_of_nonneg_left hms' hq₁.le
      have pm₂ := mul_le_mul_of_nonneg_left hms' hq₂.le
      have pσ : 0 ≤ P.σ * P.β * CI := by positivity
      have pσI := mul_le_mul_of_nonneg_left hIs' (mul_nonneg hσ hβ.le)
      have pm₁0 := mul_nonneg hq₁.le hms
      have pm₂0 := mul_nonneg hq₂.le hms
      have pI0 := mul_nonneg hβ.le hIs
      have pσI0 := mul_nonneg (mul_nonneg hσ hβ.le) hIs
      simp only [hy] at h0 h1 h2 ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · simp only [field, Matrix.cons_val, hrw]
        have := lower_bound_S (b := P.b) (ρ := P.ρ) (h := P.δ / (1 + P.α * m)) (δ := P.δ)
          (K := K) (c := c) (a := P.β * u s 3 + P.q₁ * m + P.q₂ * m + P.μ) (S := u s 0)
          (V := u s 1) (Q := u s 2) (E := ε * Real.exp (K * s)) hb hρ.le hh0 hh1 hEpos h0 h1 h2
          (by linarith) (by simp only [hc]; linarith) (by simp only [hK]; linarith)
        linarith
      · simp only [field, Matrix.cons_val, hrw]
        have := lower_bound_V (k := P.q₂ * m) (lam := P.lam) (r := P.ρ + P.μ) (c := c)
          (S := u s 0) (V := u s 1) (Q := u s 2) (E := ε * Real.exp (K * s)) (K := K)
          pm₂0 hlam.le hEpos h0 h1 h2 (by linarith) (by simp only [hc]; linarith)
          (by simp only [hK]; linarith)
        linarith
      · simp only [field, Matrix.cons_val, hrw]
        have := lower_bound_Q (k := P.q₁ * m) (e := P.δ / (1 + P.α * m) + P.σ * P.β * u s 3 +
          (P.lam + P.μ)) (c := c) (S := u s 0) (Q := u s 2) (E := ε * Real.exp (K * s))
          (K := K) pm₁0 hEpos h0 h2 (by linarith) (by simp only [hc]; linarith)
          (by simp only [hK]; linarith)
        linarith
    -- the first time a perturbed component vanishes
    by_contra hcon
    push Not at hcon
    obtain ⟨j₀, hj₀, hj₀'⟩ := hcon
    have hTA : T ∈ A := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj₀
      have hT' : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
      rcases hj₀ with rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨hT', hj₀'⟩)
      · exact Or.inl (Or.inr ⟨hT', hj₀'⟩)
      · exact Or.inr ⟨hT', hj₀'⟩
    have hne : A.Nonempty := ⟨T, hTA⟩
    set t₀ := sInf A
    have ht₀A : t₀ ∈ A := hAc.csInf_mem hne hbdd
    have ht₀T := hAsub ht₀A
    have hbefore : ∀ s ∈ Ico 0 t₀, 0 < y 0 s ∧ 0 < y 1 s ∧ 0 < y 2 s := by
      intro s hs
      have hsA : s ∉ A := notMem_of_lt_csInf hs.2 hbdd
      have hsI : s ∈ Icc 0 T := ⟨hs.1, by linarith [hs.2, ht₀T.2]⟩
      simp only [hA, mem_union, mem_inter_iff, mem_preimage, mem_Iic, not_or, not_and,
        not_le] at hsA
      exact ⟨hsA.1.1 hsI, hsA.1.2 hsI, hsA.2 hsI⟩
    have hpos : ∀ j ∈ ({0, 1, 2} : Finset (Fin 4)), 0 < y j t₀ := by
      intro j hj
      refine pos_of_deriv_ge (c := c) ht₀T.1 ((hyc j).mono (Icc_subset_Icc le_rfl ht₀T.2))
        (fun s hs => hyd j s hs.1) (fun s hs => ?_) (hy0 j)
      obtain ⟨b0, b1, b2⟩ := hbefore s hs
      exact hlow s hs.1 (by linarith [hs.2, ht₀T.2]) b0 b1 b2 j hj
    rcases ht₀A with (h | h) | h
    · exact absurd h.2 (not_le.2 (hpos 0 (by simp)))
    · exact absurd h.2 (not_le.2 (hpos 1 (by simp)))
    · exact absurd h.2 (not_le.2 (hpos 2 (by simp)))
  have hfin : ∀ j ∈ ({0, 1, 2} : Finset (Fin 4)), 0 ≤ u T j := by
    intro j hj
    refine le_of_forall_pos_lt_add fun η hη => ?_
    have := hpert (η / Real.exp (K * T)) (by positivity) j hj
    rwa [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at this
  exact ⟨hfin 0 (by simp), hfin 1 (by simp), hfin 2 (by simp)⟩

end Positivity

section Lyapunov

variable {P : Params} {f : ℝ → ℝ} {τ : ℝ} {u : ℝ → Fin 4 → ℝ}

/-- **The region `Γ`.** States with nonnegative components and `S + V + Q + I ≤ b / μ`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, the set `Γ` of histories with values
in this region. -/
def feasibleRegion (P : Params) : Set (Fin 4 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 + x 3 ≤ P.b / P.μ}

/-- **Positive invariance of `Γ`.** For admissible parameters and a memory kernel, a solution whose
history lies in `Γ` on `[-τ, 0]` stays in `Γ` at every `t ≥ 0`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, Theorem 1. -/
theorem IsSolution.mapsTo_feasibleRegion (hP : P.Admissible) (hf : IsMemoryKernel f τ)
    (hu : IsSolution P f τ u) (hhist : ∀ s ∈ Icc (-τ) 0, u s ∈ feasibleRegion P) {t : ℝ}
    (ht : 0 ≤ t) : u t ∈ feasibleRegion P := by
  have h00 : (0 : ℝ) ∈ Icc (-τ) 0 := ⟨by linarith [hf.pos], le_rfl⟩
  refine ⟨fun i => hu.nonneg hP hf (fun s hs i => (hhist s hs).1 i) ht i, ?_⟩
  have h := hu.total_le hP hf ((hhist 0 h00).1 3) ht
  have hN0 := (hhist 0 h00).2
  have : (u 0 0 + u 0 1 + u 0 2 + u 0 3 - P.b / P.μ) * Real.exp (-P.μ * t) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  linarith

/-- **Boundedness of the total population.** For admissible parameters, a memory kernel and a
solution with `I(0) ≥ 0`, `N(t) ≤ max (N(0)) (b / μ)` for every `t ≥ 0`, where `N = S + V + Q + I`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, Theorem 1. -/
theorem IsSolution.total_le_max (hP : P.Admissible) (hf : IsMemoryKernel f τ)
    (hu : IsSolution P f τ u) (h0 : 0 ≤ u 0 3) {t : ℝ} (ht : 0 ≤ t) :
    u t 0 + u t 1 + u t 2 + u t 3 ≤ max (u 0 0 + u 0 1 + u 0 2 + u 0 3) (P.b / P.μ) := by
  have h := hu.total_le hP hf h0 ht
  have he0 := Real.exp_pos (-P.μ * t)
  have he1 : Real.exp (-P.μ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hP.μ_pos])
  have h1 := mul_le_mul_of_nonneg_right (le_max_left (u 0 0 + u 0 1 + u 0 2 + u 0 3)
    (P.b / P.μ)) he0.le
  have h2 := mul_le_mul_of_nonneg_right (le_max_right (u 0 0 + u 0 1 + u 0 2 + u 0 3)
    (P.b / P.μ)) (sub_nonneg.2 he1)
  nlinarith

/-- **Lyapunov function at the disease-free state.**
`W = (S + V + Q + I - b / μ)² / 2 + (2 μ + γ) / β · I`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 4, proof of Theorem 4. -/
noncomputable def lyapunov (P : Params) (x : Fin 4 → ℝ) : ℝ :=
  (x 0 + x 1 + x 2 + x 3 - P.b / P.μ) ^ 2 / 2 + (2 * P.μ + P.γ) / P.β * x 3

/-- **Derivative bound for the Lyapunov function.** For admissible parameters with `R₀ ≤ 1`, every
memory value `m` and every state with `V, Q, I ≥ 0`, the derivative
`(N - b / μ) (b - μ N - γ I) + (2 μ + γ) / β · I'` of `W` along the field, with `N = S + V + Q + I`
and `I'` the `I`-component of the field, is at most `-(γ + μ) I²`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 4, inequality (5). -/
theorem lyapunov_deriv_le (hP : P.Admissible) (hR : reproductionNumber P ≤ 1) (m : ℝ)
    {x : Fin 4 → ℝ} (h1 : 0 ≤ x 1) (h2 : 0 ≤ x 2) (h3 : 0 ≤ x 3) :
    (x 0 + x 1 + x 2 + x 3 - P.b / P.μ) * (P.b - P.μ * (x 0 + x 1 + x 2 + x 3) - P.γ * x 3) +
      (2 * P.μ + P.γ) / P.β * field P m x 3 ≤ -(P.γ + P.μ) * x 3 ^ 2 := by
  have hμ := hP.μ_pos
  have hβ := hP.β_pos
  have hγ := hP.γ_pos
  have hbR : P.b / P.μ - (P.γ + P.μ) / P.β ≤ 0 := by
    have : P.b * P.β ≤ P.μ * (P.γ + P.μ) := by
      by_contra h
      push Not at h
      exact absurd hR (not_le.2 ((one_lt_iff hP).2 h))
    rw [sub_nonpos, div_le_div_iff₀ hμ hβ]
    linarith
  have e : (x 0 + x 1 + x 2 + x 3 - P.b / P.μ) *
      (P.b - P.μ * (x 0 + x 1 + x 2 + x 3) - P.γ * x 3) +
      (2 * P.μ + P.γ) / P.β * field P m x 3 =
      -P.μ * (x 0 + x 1 + x 2 - P.b / P.μ) ^ 2 - (P.γ + P.μ) * x 3 ^ 2 -
        (2 * P.μ + P.γ) * x 3 * (x 1 + (1 - P.σ) * x 2) +
        (2 * P.μ + P.γ) * x 3 * (P.b / P.μ - (P.γ + P.μ) / P.β) := by
    simp only [field, Matrix.cons_val]
    field_simp
    ring
  rw [e]
  have hσ := hP.σ_lt_one
  have p1 : 0 ≤ (2 * P.μ + P.γ) * x 3 * (x 1 + (1 - P.σ) * x 2) := by
    have : 0 ≤ (1 - P.σ) * x 2 := mul_nonneg (by linarith) h2
    positivity
  have p2 : (2 * P.μ + P.γ) * x 3 * (P.b / P.μ - (P.γ + P.μ) / P.β) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hbR
  nlinarith [sq_nonneg (x 0 + x 1 + x 2 - P.b / P.μ)]

private theorem IsSolution.hasDerivWithinAt_lyapunov (hu : IsSolution P f τ u) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => lyapunov P (u s))
      ((u t 0 + u t 1 + u t 2 + u t 3 - P.b / P.μ) *
          (P.b - P.μ * (u t 0 + u t 1 + u t 2 + u t 3) - P.γ * u t 3) +
        (2 * P.μ + P.γ) / P.β * field P (memory f τ (fun s => u s 3) t) (u t) 3) (Ici t) t := by
  have hN := (hu.hasDerivWithinAt_total ht).sub_const (P.b / P.μ)
  have h1 := (hN.pow 2).div_const 2
  have h2 := (hu.hasDerivWithinAt_apply 3 ht).const_mul ((2 * P.μ + P.γ) / P.β)
  convert h1.add h2 using 1
  · rfl
  · ring

private theorem continuousOn_lyapunov (hf : IsMemoryKernel f τ) (hu : IsSolution P f τ u) :
    ContinuousOn (fun s => lyapunov P (u s)) (Ici 0) := by
  have h := hu.continuousOn.mono (Ici_subset_Ici.2 (by linarith [hf.pos] : -τ ≤ 0))
  unfold lyapunov
  have h0 := (continuous_apply 0).comp_continuousOn h
  have h1 := (continuous_apply 1).comp_continuousOn h
  have h2 := (continuous_apply 2).comp_continuousOn h
  have h3 := (continuous_apply 3).comp_continuousOn h
  exact (((((h0.add h1).add h2).add h3).sub continuousOn_const).pow 2).div_const 2 |>.add
    (h3.const_smul ((2 * P.μ + P.γ) / P.β))

/-- **Integrated Lyapunov inequality.** For admissible parameters, a memory kernel, `R₀ ≤ 1` and a
solution with nonnegative history on `[-τ, 0]`, `W(u t) + (γ + μ) ∫₀ᵗ I² ≤ W(u 0)` for every
`t ≥ 0`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 4, proof of Theorem 4. -/
theorem IsSolution.lyapunov_add_integral_le (hP : P.Admissible) (hf : IsMemoryKernel f τ)
    (hu : IsSolution P f τ u) (hR : reproductionNumber P ≤ 1)
    (hhist : ∀ s ∈ Icc (-τ) 0, ∀ i, 0 ≤ u s i) {t : ℝ} (ht : 0 ≤ t) :
    lyapunov P (u t) + (P.γ + P.μ) * ∫ s in (0 : ℝ)..t, u s 3 ^ 2 ≤ lyapunov P (u 0) := by
  set g : ℝ → ℝ := fun s => u (max s 0) 3 ^ 2 with hg
  have hgc : Continuous g :=
    ((hu.continuousOn_apply_Ici_zero hf 3).comp_continuous (by fun_prop)
      fun s => le_max_right _ _).pow 2
  have hint : ∀ v, 0 ≤ v → ∫ s in (0 : ℝ)..v, u s 3 ^ 2 = ∫ s in (0 : ℝ)..v, g s := by
    intro v hv
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hv] at hs
    simp [hg, max_eq_left hs.1]
  rw [hint t ht]
  have hG : ∀ v, HasDerivAt (fun w => ∫ s in (0 : ℝ)..w, g s) (g v) v :=
    fun v => (hgc.integral_hasStrictDerivAt 0 v).hasDerivAt
  have h := le_gronwallBound_of_hasDerivWithinAt
    (g := fun s => lyapunov P (u s) + (P.γ + P.μ) * ∫ w in (0 : ℝ)..s, g w)
    (g' := fun s => ((u s 0 + u s 1 + u s 2 + u s 3 - P.b / P.μ) *
          (P.b - P.μ * (u s 0 + u s 1 + u s 2 + u s 3) - P.γ * u s 3) +
        (2 * P.μ + P.γ) / P.β * field P (memory f τ (fun v => u v 3) s) (u s) 3) +
        (P.γ + P.μ) * g s)
    (δ := lyapunov P (u 0)) (K := 0) (ε := 0)
    (((continuousOn_lyapunov hf hu).mono Icc_subset_Ici_self).add
      ((continuous_const.mul (continuous_iff_continuousAt.2 fun v =>
        (hG v).continuousAt)).continuousOn))
    (fun s hs => (hu.hasDerivWithinAt_lyapunov hs.1).add
      (((hG s).const_mul (P.γ + P.μ)).hasDerivWithinAt))
    (by simp) (fun s hs => by
      have hnn := fun i => hu.nonneg hP hf hhist hs.1 i
      have := lyapunov_deriv_le hP hR (memory f τ (fun v => u v 3) s) (hnn 1) (hnn 2) (hnn 3)
      simp only [hg, max_eq_left hs.1, zero_mul, add_zero]
      linarith) t ⟨ht, le_rfl⟩
  simpa [gronwallBound_K0] using h

end Lyapunov

section Attractivity

variable {P : Params} {f : ℝ → ℝ} {τ : ℝ} {u : ℝ → Fin 4 → ℝ}

private theorem IsSolution.apply_le_max (hP : P.Admissible) (hf : IsMemoryKernel f τ)
    (hu : IsSolution P f τ u) (hhist : ∀ s ∈ Icc (-τ) 0, ∀ i, 0 ≤ u s i) {t : ℝ}
    (ht : 0 ≤ t) (i : Fin 4) :
    0 ≤ u t i ∧ u t i ≤ max (u 0 0 + u 0 1 + u 0 2 + u 0 3) (P.b / P.μ) := by
  have h00 : (0 : ℝ) ∈ Icc (-τ) 0 := ⟨by linarith [hf.pos], le_rfl⟩
  have hnn := fun j => hu.nonneg hP hf hhist ht j
  have hN := hu.total_le_max hP hf (hhist 0 h00 3) ht
  refine ⟨hnn i, ?_⟩
  have hle : u t i ≤ ∑ j, u t j := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  rw [Fin.sum_univ_four] at hle
  linarith

/-- **The prevalence dies out below the threshold.** For admissible parameters, a memory kernel,
`R₀ ≤ 1` and a solution with nonnegative history on `[-τ, 0]`, `I(t) → 0` as `t → ∞`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 4, proof of Theorem 4. -/
theorem IsSolution.tendsto_infected_zero (hP : P.Admissible) (hf : IsMemoryKernel f τ)
    (hu : IsSolution P f τ u) (hR : reproductionNumber P ≤ 1)
    (hhist : ∀ s ∈ Icc (-τ) 0, ∀ i, 0 ≤ u s i) : Tendsto (fun t => u t 3) atTop (𝓝 0) := by
  have h00 : (0 : ℝ) ∈ Icc (-τ) 0 := ⟨by linarith [hf.pos], le_rfl⟩
  set B := max (u 0 0 + u 0 1 + u 0 2 + u 0 3) (P.b / P.μ) with hB
  have hbd := fun t (ht : 0 ≤ t) i => hu.apply_le_max hP hf hhist ht i
  have hB0 : 0 ≤ B := (hbd 0 le_rfl 0).1.trans (hbd 0 le_rfl 0).2
  have hβ := hP.β_pos; have hσ := hP.σ_nonneg; have hγ := hP.γ_pos; have hμ := hP.μ_pos
  set C := 2 * B * (B * (P.β * B + P.σ * P.β * B + (P.γ + P.μ))) with hC
  have hC0 : 0 ≤ C := by positivity
  set g : ℝ → ℝ := fun s => u (max s 0) 3 ^ 2 with hg
  have hgc : Continuous g :=
    ((hu.continuousOn_apply_Ici_zero hf 3).comp_continuous (by fun_prop)
      fun s => le_max_right _ _).pow 2
  -- `I²` is Lipschitz on `[0, ∞)`
  have hlip : ∀ x y, 0 ≤ x → x ≤ y → |g y - g x| ≤ C * (y - x) := by
    intro x y hx hxy
    have h := norm_image_sub_le_of_norm_deriv_right_le_segment
      (f := fun s => u s 3 ^ 2)
      (f' := fun s => 2 * u s 3 * field P (memory f τ (fun v => u v 3) s) (u s) 3)
      (C := C) (a := x) (b := y)
      (((hu.continuousOn_apply_Ici_zero hf 3).pow 2).mono fun s hs => by
        simp only [mem_Ici]; linarith [hs.1])
      (fun s hs => by
        have := (hu.hasDerivWithinAt_apply 3 (by linarith [hs.1] : 0 ≤ s)).pow 2
        convert this using 1
        simp only [Nat.cast_ofNat]; ring)
      (fun s hs => by
        have hs0 : 0 ≤ s := by linarith [hs.1]
        obtain ⟨a0, b0⟩ := hbd s hs0 0
        obtain ⟨a2, b2⟩ := hbd s hs0 2
        obtain ⟨a3, b3⟩ := hbd s hs0 3
        simp only [field, Matrix.cons_val, Real.norm_eq_abs]
        rw [abs_le]
        have k1 : 0 ≤ P.β * u s 0 + P.σ * P.β * u s 2 := by positivity
        have k2 : P.β * u s 0 + P.σ * P.β * u s 2 ≤ P.β * B + P.σ * P.β * B := by
          have := mul_le_mul_of_nonneg_left b0 hβ.le
          have := mul_le_mul_of_nonneg_left b2 (mul_nonneg hσ hβ.le)
          linarith
        have k3 : u s 3 * u s 3 ≤ B * B := mul_le_mul b3 b3 a3 hB0
        have k4 : 0 ≤ u s 3 * u s 3 := mul_nonneg a3 a3
        constructor <;> nlinarith [mul_le_mul k3 k2 k1 (mul_nonneg hB0 hB0),
          mul_nonneg k4 k1, mul_le_mul_of_nonneg_left k3 (by linarith : (0 : ℝ) ≤ P.γ + P.μ)])
      y ⟨hxy, le_rfl⟩
    simpa [hg, max_eq_left hx, max_eq_left (hx.trans hxy), Real.norm_eq_abs] using h
  have huc : UniformContinuousOn g (Ici 0) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    refine ⟨ε / (C + 1), by positivity, fun x hx y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    have hlt : C * |x - y| < ε := by
      have : |x - y| < ε / (C + 1) := hxy
      calc C * |x - y| ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left this.le hC0
        _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    rcases le_total x y with h | h
    · have h1 := hlip x y hx h
      have e : |x - y| = y - x := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [e] at hlt
      rw [abs_sub_comm]
      linarith
    · have h1 := hlip y x hy h
      have e : |x - y| = x - y := abs_of_nonneg (by linarith)
      rw [e] at hlt
      linarith
  -- the integral of `I²` converges
  have hmono : Monotone fun t => ∫ s in (0 : ℝ)..t, g s := by
    intro a b hab
    have := intervalIntegral.integral_add_adjacent_intervals
      (hgc.intervalIntegrable (μ := volume) 0 a) (hgc.intervalIntegrable (μ := volume) a b)
    have hnn : 0 ≤ ∫ s in a..b, g s :=
      intervalIntegral.integral_nonneg hab fun s _ => sq_nonneg _
    simp only
    linarith
  have hW0 : 0 ≤ lyapunov P (u 0) := by
    unfold lyapunov
    have := hhist 0 h00 3
    positivity
  have hγμ : 0 < P.γ + P.μ := by linarith
  have hbdd : BddAbove (Set.range fun t => ∫ s in (0 : ℝ)..t, g s) := by
    refine ⟨lyapunov P (u 0) / (P.γ + P.μ), ?_⟩
    rintro _ ⟨t, rfl⟩
    rcases le_total 0 t with ht | ht
    · have h := hu.lyapunov_add_integral_le hP hf hR hhist ht
      have hWt : 0 ≤ lyapunov P (u t) := by
        unfold lyapunov
        have := (hbd t ht 3).1
        positivity
      have hint : ∫ s in (0 : ℝ)..t, u s 3 ^ 2 = ∫ s in (0 : ℝ)..t, g s := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le ht] at hs
        simp [hg, max_eq_left hs.1]
      rw [hint] at h
      rw [le_div_iff₀ hγμ]
      linarith
    · have : ∫ s in (0 : ℝ)..t, g s ≤ 0 := by
        have := hmono ht
        simpa using this
      exact this.trans (by positivity)
  have hlim := MetaMathlibExt.tendsto_zero_of_uniformContinuousOn_Ici_of_integral_tendsto huc
    (tendsto_atTop_ciSup hmono hbdd)
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim (ε ^ 2) (by positivity)
  refine ⟨max N 0, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
  have := hN t ((le_max_left _ _).trans ht)
  simp only [hg, max_eq_left ht0, Real.dist_eq, sub_zero] at this ⊢
  have h3 := (hbd t ht0 3).1
  rw [abs_of_nonneg (sq_nonneg _)] at this
  rw [abs_of_nonneg h3]
  nlinarith

end Attractivity

section Attractivity2

variable {P : Params} {f : ℝ → ℝ} {τ : ℝ} {u : ℝ → Fin 4 → ℝ}

private theorem tendsto_of_eventually_le_ge {x : ℝ → ℝ} {L : ℝ}
    (hup : ∀ ε > 0, ∀ᶠ t in atTop, x t ≤ L + ε) (hlo : ∀ ε > 0, ∀ᶠ t in atTop, L - ε ≤ x t) :
    Tendsto x atTop (𝓝 L) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [hlo ((L - a) / 2) (by linarith)] with t ht
    linarith
  · filter_upwards [hup ((a - L) / 2) (by linarith)] with t ht
    linarith

/-- **Global attractivity of the disease-free state.** For admissible parameters, a memory kernel
and `R₀ ≤ 1`, every solution with nonnegative history on `[-τ, 0]` tends to `E⁰`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 4, Theorem 4. -/
theorem IsSolution.tendsto_dfe (hP : P.Admissible) (hf : IsMemoryKernel f τ)
    (hu : IsSolution P f τ u) (hR : reproductionNumber P ≤ 1)
    (hhist : ∀ s ∈ Icc (-τ) 0, ∀ i, 0 ≤ u s i) : Tendsto u atTop (𝓝 (dfe P)) := by
  have hτ := hf.pos
  set B := max (u 0 0 + u 0 1 + u 0 2 + u 0 3) (P.b / P.μ) with hB
  have hbd := fun t (ht : 0 ≤ t) i => hu.apply_le_max hP hf hhist ht i
  have hB0 : 0 ≤ B := (hbd 0 le_rfl 0).1.trans (hbd 0 le_rfl 0).2
  have hβ := hP.β_pos; have hσ := hP.σ_nonneg; have hγ := hP.γ_pos; have hμ := hP.μ_pos
  have hρ := hP.ρ_pos; have hlam := hP.lam_pos; have hq₁ := hP.q₁_pos; have hq₂ := hP.q₂_pos
  have hδ := hP.δ_pos; have hα := hP.α_pos
  have hI := hu.tendsto_infected_zero hP hf hR hhist
  have hIev : ∀ ε > 0, ∀ᶠ t in atTop, u t 3 ≤ ε := fun ε hε =>
    (hI.eventually (gt_mem_nhds hε)).mono fun t ht => ht.le
  have hIge : ∀ᶠ t in atTop, 0 ≤ u t 3 :=
    (eventually_ge_atTop 0).mono fun t ht => (hbd t ht 3).1
  -- the memory tends to `0`
  have hmem : ∀ ε > 0, ∀ᶠ t in atTop, memory f τ (fun v => u v 3) t ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hIev ε hε)
    filter_upwards [eventually_ge_atTop (max N 0 + τ)] with t ht
    have ht0 : 0 ≤ t - τ := by linarith [le_max_right N 0]
    exact memory_le hf ((hu.continuousOn_apply 3).mono fun v hv => by
        simp only [mem_Ici]; linarith [hv.1])
      fun v hv => hN v (by linarith [hv.1, le_max_left N 0])
  have hmnn : ∀ t, 0 ≤ t → 0 ≤ memory f τ (fun v => u v 3) t := fun t ht =>
    memory_nonneg hf fun v hv => by
      rcases le_or_gt v 0 with h | h
      · exact hhist v ⟨by linarith [hv.1], h⟩ 3
      · exact (hbd v h.le 3).1
  -- the total population tends to `b / μ`
  have hNup : ∀ ε > 0, ∀ᶠ t in atTop, u t 0 + u t 1 + u t 2 + u t 3 - P.b / P.μ ≤ ε :=
    fun ε hε => by
      have hg' : ∀ ε > 0, ∀ᶠ t in atTop, -(P.γ * u t 3) ≤ ε :=
        (fun ε hε => hIge.mono fun t ht => by nlinarith)
      simpa using eventually_le_of_hasDerivWithinAt_le
        (f := fun t => u t 0 + u t 1 + u t 2 + u t 3 - P.b / P.μ)
        (g := fun t => -(P.γ * u t 3)) (G := 0) (k := P.μ) (t₀ := 0) hμ
        ((hu.continuousOn_total hf).sub continuousOn_const)
        (fun t ht => (hu.hasDerivWithinAt_total ht).sub_const _)
        (hle := fun t ht => by field_simp; ring_nf; rfl)
        (hg := fun e he => by simpa using hg' e he) (hε := hε)
  have hNlo : ∀ ε > 0, ∀ᶠ t in atTop, P.b / P.μ - (u t 0 + u t 1 + u t 2 + u t 3) ≤ ε :=
    fun ε hε => by
      have hg' : ∀ ε > 0, ∀ᶠ t in atTop, P.γ * u t 3 ≤ ε :=
        (fun ε hε => by
          filter_upwards [hIev (ε / P.γ) (by positivity)] with t ht
          rwa [le_div_iff₀ hγ, mul_comm] at ht)
      simpa using eventually_le_of_hasDerivWithinAt_le
        (f := fun t => P.b / P.μ - (u t 0 + u t 1 + u t 2 + u t 3))
        (g := fun t => P.γ * u t 3) (G := 0) (k := P.μ) (t₀ := 0) hμ
        (continuousOn_const.sub (hu.continuousOn_total hf))
        (fun t ht => (hu.hasDerivWithinAt_total ht).const_sub _)
        (hle := fun t ht => by field_simp; ring_nf; rfl)
        (hg := fun e he => by simpa using hg' e he) (hε := hε)
  -- the isolated class tends to `0`
  have hQ : ∀ ε > 0, ∀ᶠ t in atTop, u t 2 ≤ ε :=
    fun ε hε => by
      have hg' : ∀ ε > 0, ∀ᶠ t in atTop, P.q₁ * B * memory f τ (fun v => u v 3) t ≤ ε :=
        (fun ε hε => by
          filter_upwards [hmem (ε / (P.q₁ * B + 1)) (by positivity)] with t ht
          have hk : P.q₁ * B * (ε / (P.q₁ * B + 1)) ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
          have := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ P.q₁ * B)
          linarith)
      simpa using eventually_le_of_hasDerivWithinAt_le
        (f := fun t => u t 2)
        (g := fun t => P.q₁ * B * memory f τ (fun v => u v 3) t) (G := 0) (k := P.lam + P.μ)
        (t₀ := 0) (by linarith)
        (hu.continuousOn_apply_Ici_zero hf 2)
        (fun t ht => hu.hasDerivWithinAt_apply 2 ht)
        (hle := (fun t ht => by
          obtain ⟨a0, b0⟩ := hbd t ht 0
          obtain ⟨a2, _⟩ := hbd t ht 2
          obtain ⟨a3, _⟩ := hbd t ht 3
          have hm := hmnn t ht
          simp only [field, Matrix.cons_val]
          have h1 : 0 ≤ P.δ / (1 + P.α * memory f τ (fun v => u v 3) t) * u t 2 := by
            positivity
          have h2 : 0 ≤ P.σ * P.β * u t 2 * u t 3 := by positivity
          have h3 := mul_le_mul_of_nonneg_left b0 (mul_nonneg hq₁.le hm)
          nlinarith))
        (hg := fun e he => by simpa using hg' e he) (hε := hε)
  -- the vaccinated class tends to `0`
  have hV : ∀ ε > 0, ∀ᶠ t in atTop, u t 1 ≤ ε :=
    fun ε hε => by
      have hg' : ∀ ε > 0, ∀ᶠ t in atTop,
          P.q₂ * B * memory f τ (fun v => u v 3) t + P.lam * u t 2 ≤ ε :=
        (fun ε hε => by
          filter_upwards [hmem (ε / 2 / (P.q₂ * B + 1)) (by positivity),
            hQ (ε / 2 / P.lam) (by positivity)] with t ht ht'
          have hk : P.q₂ * B * (ε / 2 / (P.q₂ * B + 1)) ≤ ε / 2 := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
          have := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ P.q₂ * B)
          have h2 : P.lam * u t 2 ≤ ε / 2 := by
            rwa [le_div_iff₀ hlam, mul_comm] at ht'
          linarith)
      simpa using eventually_le_of_hasDerivWithinAt_le
        (f := fun t => u t 1)
        (g := fun t => P.q₂ * B * memory f τ (fun v => u v 3) t + P.lam * u t 2) (G := 0)
        (k := P.ρ + P.μ) (t₀ := 0) (by linarith)
        (hu.continuousOn_apply_Ici_zero hf 1)
        (fun t ht => hu.hasDerivWithinAt_apply 1 ht)
        (hle := (fun t ht => by
          obtain ⟨a0, b0⟩ := hbd t ht 0
          have hm := hmnn t ht
          simp only [field, Matrix.cons_val]
          have h3 := mul_le_mul_of_nonneg_left b0 (mul_nonneg hq₂.le hm)
          nlinarith))
        (hg := fun e he => by simpa using hg' e he) (hε := hε)
  have hge : ∀ i, ∀ᶠ t in atTop, 0 ≤ u t i := fun i =>
    (eventually_ge_atTop 0).mono fun t ht => (hbd t ht i).1
  refine tendsto_pi_nhds.2 fun i => ?_
  fin_cases i
  · apply tendsto_of_eventually_le_ge
    · intro ε hε
      filter_upwards [hNup ε hε, hge 1, hge 2, hge 3] with t h1 h2 h3 h4
      simp [dfe]
      linarith
    · intro ε hε
      filter_upwards [hNlo (ε / 4) (by positivity), hV (ε / 4) (by positivity),
        hQ (ε / 4) (by positivity), hIev (ε / 4) (by positivity)] with t h1 h2 h3 h4
      simp [dfe]
      linarith
  · apply tendsto_of_eventually_le_ge
    · intro ε hε
      filter_upwards [hV ε hε] with t h
      simp [dfe]
      linarith
    · intro ε hε
      filter_upwards [hge 1] with t h
      simp [dfe]
      linarith
  · apply tendsto_of_eventually_le_ge
    · intro ε hε
      filter_upwards [hQ ε hε] with t h
      simp [dfe]
      linarith
    · intro ε hε
      filter_upwards [hge 2] with t h
      simp [dfe]
      linarith
  · apply tendsto_of_eventually_le_ge
    · intro ε hε
      filter_upwards [hIev ε hε] with t h
      simp [dfe]
      linarith
    · intro ε hε
      filter_upwards [hge 3] with t h
      simp [dfe]
      linarith

end Attractivity2

section Stability

open MathlibExt.Dynamics.DelayEquilibriumStability

variable {P : Params} {f : ℝ → ℝ} {τ : ℝ} {u : ℝ → Fin 4 → ℝ}

private theorem sq_le_of_abs_le {x d : ℝ} (h : |x| ≤ 4 * d) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    x ^ 2 ≤ 16 * d := by
  have h1 : x ^ 2 ≤ (4 * d) ^ 2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  nlinarith

private theorem IsSolution.prevalence_bound (hP : P.Admissible) (hf : IsMemoryKernel f τ)
    (hu : IsSolution P f τ u) (hR : reproductionNumber P ≤ 1)
    (hhist : ∀ s ∈ Icc (-τ) 0, ∀ i, 0 ≤ u s i) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (h0 : ∀ i, |u 0 i - dfe P i| < δ) {s : ℝ} (hs : 0 ≤ s) :
    (2 * P.μ + P.γ) / P.β * u s 3 ≤ (8 + (2 * P.μ + P.γ) / P.β) * δ := by
  have hS0 := abs_lt.1 (h0 0)
  have hV0 := abs_lt.1 (h0 1)
  have hQ0 := abs_lt.1 (h0 2)
  have hI0 := abs_lt.1 (h0 3)
  have hd0 : dfe P 0 = P.b / P.μ := rfl
  have hd1 : dfe P 1 = 0 := rfl
  have hd2 : dfe P 2 = 0 := rfl
  have hd3 : dfe P 3 = 0 := rfl
  rw [hd0] at hS0
  rw [hd1, sub_zero] at hV0
  rw [hd2, sub_zero] at hQ0
  rw [hd3, sub_zero] at hI0
  have hc : 0 < (2 * P.μ + P.γ) / P.β := by
    have := hP.μ_pos; have := hP.γ_pos; have := hP.β_pos; positivity
  have hN : |u 0 0 + u 0 1 + u 0 2 + u 0 3 - P.b / P.μ| ≤ 4 * δ := by
    rw [abs_le]; constructor <;> linarith
  have hsq := sq_le_of_abs_le hN hδ0.le hδ1
  have hW0 : lyapunov P (u 0) ≤ (8 + (2 * P.μ + P.γ) / P.β) * δ := by
    have : (2 * P.μ + P.γ) / P.β * u 0 3 ≤ (2 * P.μ + P.γ) / P.β * δ :=
      mul_le_mul_of_nonneg_left hI0.2.le hc.le
    unfold lyapunov
    linarith
  have h := hu.lyapunov_add_integral_le hP hf hR hhist hs
  have hint : 0 ≤ (P.γ + P.μ) * ∫ v in (0 : ℝ)..s, u v 3 ^ 2 := by
    have := hP.γ_pos; have := hP.μ_pos
    have : 0 ≤ ∫ v in (0 : ℝ)..s, u v 3 ^ 2 :=
      intervalIntegral.integral_nonneg hs fun v _ => sq_nonneg _
    positivity
  have hW : (2 * P.μ + P.γ) / P.β * u s 3 ≤ lyapunov P (u s) := by
    unfold lyapunov
    have := sq_nonneg (u s 0 + u s 1 + u s 2 + u s 3 - P.b / P.μ)
    linarith
  linarith

private theorem IsSolution.total_lower (hP : P.Admissible) (hf : IsMemoryKernel f τ)
    (hu : IsSolution P f τ u) {M : ℝ} (hM : ∀ s, 0 ≤ s → u s 3 ≤ M) {s : ℝ} (hs : 0 ≤ s) :
    P.b / P.μ - (u s 0 + u s 1 + u s 2 + u s 3) ≤
      max (P.b / P.μ - (u 0 0 + u 0 1 + u 0 2 + u 0 3)) (P.γ * M / P.μ) := by
  have hμ := hP.μ_pos
  have hγ := hP.γ_pos
  exact (le_of_hasDerivWithinAt_le (f := fun v => P.b / P.μ - (u v 0 + u v 1 + u v 2 + u v 3))
    (f' := fun v => -(P.b - P.μ * (u v 0 + u v 1 + u v 2 + u v 3) - P.γ * u v 3))
    (K := P.γ * M) (k := P.μ) (t₀ := 0) hμ
    (continuousOn_const.sub (hu.continuousOn_total hf))
    (fun v hv => (hu.hasDerivWithinAt_total hv).const_sub _)
    (fun v hv => by
      have h1 := mul_le_mul_of_nonneg_left (hM v hv) hγ.le
      have e : P.μ * (P.b / P.μ - (u v 0 + u v 1 + u v 2 + u v 3)) =
          P.b - P.μ * (u v 0 + u v 1 + u v 2 + u v 3) := by field_simp
      linarith) hs).trans
    (add_max_sub_mul_exp_le _ _ _ (mul_nonneg hμ.le (sub_nonneg.2 hs)))

private theorem field_two_le (hP : P.Admissible) {m M B : ℝ} {x : Fin 4 → ℝ} (hm0 : 0 ≤ m)
    (hmM : m ≤ M) (hx0 : 0 ≤ x 0) (hxB : x 0 ≤ B) (hx2 : 0 ≤ x 2) (hx3 : 0 ≤ x 3)
    (hM0 : 0 ≤ M) : field P m x 2 ≤ P.q₁ * M * B - (P.lam + P.μ) * x 2 := by
  have := hP.δ_pos; have := hP.α_pos; have := hP.σ_nonneg; have := hP.β_pos
  have hq₁ := hP.q₁_pos
  simp only [field, Matrix.cons_val]
  have h1 : 0 ≤ P.δ / (1 + P.α * m) * x 2 :=
    mul_nonneg (div_nonneg hP.δ_pos.le (by nlinarith [mul_nonneg hP.α_pos.le hm0])) hx2
  have h2 : 0 ≤ P.σ * P.β * x 2 * x 3 := by positivity
  have h3 : P.q₁ * m * x 0 ≤ P.q₁ * M * B :=
    mul_le_mul (mul_le_mul_of_nonneg_left hmM hq₁.le) hxB hx0 (by positivity)
  linarith

private theorem field_one_le (hP : P.Admissible) {m M B : ℝ} {x : Fin 4 → ℝ}
    (hmM : m ≤ M) (hx0 : 0 ≤ x 0) (hxB : x 0 ≤ B) (hM0 : 0 ≤ M) :
    field P m x 1 ≤ P.q₂ * M * B + P.lam * x 2 - (P.ρ + P.μ) * x 1 := by
  have hq₂ := hP.q₂_pos
  simp only [field, Matrix.cons_val]
  have h3 : P.q₂ * m * x 0 ≤ P.q₂ * M * B :=
    mul_le_mul (mul_le_mul_of_nonneg_left hmM hq₂.le) hxB hx0 (by positivity)
  linarith

/-- **Lyapunov stability of the disease-free state.** For admissible parameters, a memory kernel and
`R₀ ≤ 1`, `E⁰` is Lyapunov stable for the solutions with nonnegative history on `[-τ, 0]`, histories
being compared with `E⁰` in the sup distance at every `s ≤ 0`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 4, Theorems 3 and 4. -/
theorem isLyapunovStable_dfe (hP : P.Admissible) (hf : IsMemoryKernel f τ)
    (hR : reproductionNumber P ≤ 1) :
    IsLyapunovStable (fun u => IsSolution P f τ u ∧ ∀ s ∈ Icc (-τ) 0, ∀ i, 0 ≤ u s i)
      (dfe P) := by
  have hτ := hf.pos
  have hβ := hP.β_pos; have hγ := hP.γ_pos; have hμ := hP.μ_pos
  have hρ := hP.ρ_pos; have hlam := hP.lam_pos; have hq₁ := hP.q₁_pos; have hq₂ := hP.q₂_pos
  have hb := hP.b_pos
  obtain ⟨cW, hcWd⟩ : ∃ c, c = (2 * P.μ + P.γ) / P.β := ⟨_, rfl⟩
  have hcW : 0 < cW := by rw [hcWd]; positivity
  obtain ⟨k1, hk1d⟩ : ∃ k, k = (8 + cW) / cW := ⟨_, rfl⟩
  have hk1 : 0 < k1 := by rw [hk1d]; positivity
  have hk1c : cW * k1 = 8 + cW := by rw [hk1d]; field_simp
  obtain ⟨Bs, hBsd⟩ : ∃ B, B = P.b / P.μ + 4 := ⟨_, rfl⟩
  have hBs : 0 < Bs := by rw [hBsd]; positivity
  obtain ⟨k3, hk3d⟩ : ∃ k, k = (1 + k1) * (1 + P.q₁ * Bs / (P.lam + P.μ)) := ⟨_, rfl⟩
  have hk3 : 0 < k3 := by rw [hk3d]; positivity
  obtain ⟨k4, hk4d⟩ : ∃ k, k = 1 + (P.q₂ * (1 + k1) * Bs + P.lam * k3) / (P.ρ + P.μ) :=
    ⟨_, rfl⟩
  have hk4 : 0 < k4 := by rw [hk4d]; positivity
  obtain ⟨Kt, hKtd⟩ : ∃ K, K = 4 + P.γ * k1 / P.μ + k1 + k3 + k4 + 1 := ⟨_, rfl⟩
  have hKt : 0 < Kt := by rw [hKtd]; positivity
  intro ε hε
  refine ⟨min 1 (ε / (2 * Kt)), by positivity, ?_⟩
  rintro u ⟨hu, hhist⟩ hclose t ht
  obtain ⟨δ, hδd⟩ : ∃ d, d = min 1 (ε / (2 * Kt)) := ⟨_, rfl⟩
  rw [← hδd] at hclose
  have hδ0 : 0 < δ := by rw [hδd]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδd]; exact min_le_left _ _
  have hδε : Kt * δ ≤ ε / 2 := by
    have : δ ≤ ε / (2 * Kt) := by rw [hδd]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hcomp : ∀ s ≤ 0, ∀ i, |u s i - dfe P i| < δ := fun s hs i => by
    have := (dist_pi_lt_iff hδ0).1 (hclose s hs) i
    rwa [Real.dist_eq] at this
  have hd3 : dfe P 3 = 0 := rfl
  have h00 : (0 : ℝ) ∈ Icc (-τ) 0 := ⟨by linarith, le_rfl⟩
  have hnn := fun s (hs : 0 ≤ s) i => hu.nonneg hP hf hhist hs i
  -- prevalence
  have hIt : ∀ s, 0 ≤ s → u s 3 ≤ k1 * δ := fun s hs => by
    have h := hu.prevalence_bound hP hf hR hhist hδ0 hδ1 (hcomp 0 le_rfl) hs
    rw [← hcWd] at h
    have : cW * (k1 * δ) = (8 + cW) * δ := by rw [← mul_assoc, hk1c]
    exact le_of_mul_le_mul_left (by linarith) hcW
  have hk1δ : 0 ≤ k1 * δ := by positivity
  have hIall : ∀ s, -τ ≤ s → u s 3 ≤ (1 + k1) * δ := fun s hs => by
    have e : (1 + k1) * δ = δ + k1 * δ := by ring
    rcases le_or_gt s 0 with h | h
    · have := (abs_lt.1 (hcomp s h 3)).2
      rw [hd3, sub_zero] at this
      linarith
    · have := hIt s h.le
      linarith
  have hm : ∀ s, 0 ≤ s → memory f τ (fun v => u v 3) s ≤ (1 + k1) * δ := fun s hs =>
    memory_le hf ((hu.continuousOn_apply 3).mono fun v hv => by
        simp only [mem_Ici]; linarith [hv.1])
      fun v hv => hIall v (by linarith [hv.1])
  have hmnn : ∀ s, 0 ≤ s → 0 ≤ memory f τ (fun v => u v 3) s := fun s hs =>
    memory_nonneg hf fun v hv => by
      rcases le_or_gt v 0 with h | h
      · exact hhist v ⟨by linarith [hv.1], h⟩ 3
      · exact hnn v h.le 3
  -- history values at `0`
  have hS0 := abs_lt.1 (hcomp 0 le_rfl 0)
  have hV0 := abs_lt.1 (hcomp 0 le_rfl 1)
  have hQ0 := abs_lt.1 (hcomp 0 le_rfl 2)
  have hI0 := abs_lt.1 (hcomp 0 le_rfl 3)
  have hd0 : dfe P 0 = P.b / P.μ := rfl
  have hd1 : dfe P 1 = 0 := rfl
  have hd2 : dfe P 2 = 0 := rfl
  rw [hd0] at hS0
  rw [hd1, sub_zero] at hV0
  rw [hd2, sub_zero] at hQ0
  rw [hd3, sub_zero] at hI0
  -- the total population
  have hNup : ∀ s, 0 ≤ s → u s 0 + u s 1 + u s 2 + u s 3 ≤ P.b / P.μ + 4 * δ := fun s hs => by
    have := hu.total_le_max hP hf (hhist 0 h00 3) hs
    rcases le_total (u 0 0 + u 0 1 + u 0 2 + u 0 3) (P.b / P.μ) with h | h
    · rw [max_eq_right h] at this; linarith
    · rw [max_eq_left h] at this; linarith
  have hNlo : ∀ s, 0 ≤ s →
      P.b / P.μ - (u s 0 + u s 1 + u s 2 + u s 3) ≤ (4 + P.γ * k1 / P.μ) * δ := by
    intro s hs
    have h := hu.total_lower hP hf hIt hs
    have h4 : 0 ≤ P.γ * k1 / P.μ * δ := by positivity
    have e : (4 + P.γ * k1 / P.μ) * δ = 4 * δ + P.γ * k1 / P.μ * δ := by ring
    refine h.trans (max_le ?_ ?_)
    · linarith
    · have : P.γ * (k1 * δ) / P.μ = P.γ * k1 / P.μ * δ := by ring
      rw [this]
      linarith
  have hS : ∀ s, 0 ≤ s → u s 0 ≤ Bs := fun s hs => by
    have := hNup s hs
    have := hnn s hs 1; have := hnn s hs 2; have := hnn s hs 3
    rw [hBsd]
    linarith
  -- the isolated class
  have hQ : ∀ s, 0 ≤ s → u s 2 ≤ k3 * δ := by
    intro s hs
    have h := (le_of_hasDerivWithinAt_le (f := fun v => u v 2)
      (f' := fun v => field P (memory f τ (fun w => u w 3) v) (u v) 2)
      (K := P.q₁ * ((1 + k1) * δ) * Bs) (k := P.lam + P.μ) (t₀ := 0) (by linarith)
      (hu.continuousOn_apply_Ici_zero hf 2) (fun v hv => hu.hasDerivWithinAt_apply 2 hv)
      (fun v hv => field_two_le hP (hmnn v hv) (hm v hv) (hnn v hv 0) (hS v hv) (hnn v hv 2)
        (hnn v hv 3) (by positivity)) hs).trans
      (add_max_sub_mul_exp_le _ _ _
        (mul_nonneg (by linarith : (0 : ℝ) ≤ P.lam + P.μ) (sub_nonneg.2 hs)))
    have hx : 0 ≤ (1 + k1) * (P.q₁ * Bs / (P.lam + P.μ)) * δ := by positivity
    have e : k3 * δ = (1 + k1) * (P.q₁ * Bs / (P.lam + P.μ)) * δ + (1 + k1) * δ := by
      rw [hk3d]; ring
    have e' : (1 + k1) * δ = δ + k1 * δ := by ring
    refine h.trans (max_le ?_ ?_)
    · change u 0 2 ≤ k3 * δ
      linarith
    · have : P.q₁ * ((1 + k1) * δ) * Bs / (P.lam + P.μ) =
          (1 + k1) * (P.q₁ * Bs / (P.lam + P.μ)) * δ := by ring
      rw [this]
      linarith
  -- the vaccinated class
  have hV : ∀ s, 0 ≤ s → u s 1 ≤ k4 * δ := by
    intro s hs
    have h := (le_of_hasDerivWithinAt_le (f := fun v => u v 1)
      (f' := fun v => field P (memory f τ (fun w => u w 3) v) (u v) 1)
      (K := (P.q₂ * (1 + k1) * Bs + P.lam * k3) * δ) (k := P.ρ + P.μ) (t₀ := 0) (by linarith)
      (hu.continuousOn_apply_Ici_zero hf 1) (fun v hv => hu.hasDerivWithinAt_apply 1 hv)
      (fun v hv => by
        have h1 := field_one_le hP (hm v hv) (hnn v hv 0) (hS v hv)
          (by positivity) (P := P) (x := u v)
        have h2 := mul_le_mul_of_nonneg_left (hQ v hv) hlam.le
        have e : P.q₂ * ((1 + k1) * δ) * Bs + P.lam * (k3 * δ) =
            (P.q₂ * (1 + k1) * Bs + P.lam * k3) * δ := by ring
        linarith) hs).trans
      (add_max_sub_mul_exp_le _ _ _
        (mul_nonneg (by linarith : (0 : ℝ) ≤ P.ρ + P.μ) (sub_nonneg.2 hs)))
    have hx : 0 ≤ (P.q₂ * (1 + k1) * Bs + P.lam * k3) / (P.ρ + P.μ) * δ := by positivity
    have e : k4 * δ = δ + (P.q₂ * (1 + k1) * Bs + P.lam * k3) / (P.ρ + P.μ) * δ := by
      rw [hk4d]; ring
    refine h.trans (max_le ?_ ?_)
    · change u 0 1 ≤ k4 * δ
      linarith
    · have : (P.q₂ * (1 + k1) * Bs + P.lam * k3) * δ / (P.ρ + P.μ) =
          (P.q₂ * (1 + k1) * Bs + P.lam * k3) / (P.ρ + P.μ) * δ := by ring
      rw [this]
      linarith
  -- conclusion
  rw [dist_pi_lt_iff hε]
  intro i
  rw [Real.dist_eq]
  have e1 := hIt t ht; have e2 := hNup t ht; have e3 := hNlo t ht
  have e4 := hQ t ht; have e5 := hV t ht
  have n1 := hnn t ht 1; have n2 := hnn t ht 2; have n3 := hnn t ht 3
  have hk : (4 + P.γ * k1 / P.μ) * δ + k1 * δ + k3 * δ + k4 * δ + δ ≤ ε / 2 := by
    have : Kt * δ = (4 + P.γ * k1 / P.μ) * δ + k1 * δ + k3 * δ + k4 * δ + δ := by
      rw [hKtd]; ring
    linarith
  have p0 : 4 * δ ≤ (4 + P.γ * k1 / P.μ) * δ := by
    have : 0 ≤ P.γ * k1 / P.μ * δ := by positivity
    linarith
  have p1 : 0 ≤ k1 * δ := by positivity
  have p3 : 0 ≤ k3 * δ := by positivity
  have p4 : 0 ≤ k4 * δ := by positivity
  fin_cases i
  · change |u t 0 - P.b / P.μ| < ε
    rw [abs_lt]
    constructor <;> linarith
  · change |u t 1 - 0| < ε
    rw [sub_zero, abs_lt]
    constructor <;> linarith
  · change |u t 2 - 0| < ε
    rw [sub_zero, abs_lt]
    constructor <;> linarith
  · change |u t 3 - 0| < ε
    rw [sub_zero, abs_lt]
    constructor <;> linarith

end Stability

section Instability

open MathlibExt.Dynamics.DelayEquilibriumStability

variable {P : Params} {f : ℝ → ℝ} {τ : ℝ}

/-- **Solutions leave a neighborhood of the disease-free state.** For admissible parameters, a
memory kernel and `R₀ > 1`, there is `ε > 0` such that every solution with `I(0) > 0` is at distance
at least `ε` from `E⁰` at some time `t ≥ 0`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 4, Theorem 3. -/
theorem exists_escape_of_one_lt (hP : P.Admissible) (hf : IsMemoryKernel f τ)
    (hR : 1 < reproductionNumber P) :
    ∃ ε > 0, ∀ u, IsSolution P f τ u → 0 < u 0 3 → ∃ t, 0 ≤ t ∧ ε ≤ dist (u t) (dfe P) := by
  have hβ := hP.β_pos; have hσ := hP.σ_nonneg; have hγ := hP.γ_pos; have hμ := hP.μ_pos
  rw [one_lt_iff hP] at hR
  set κ := P.β * (P.b / P.μ) - (P.γ + P.μ) with hκ
  have hκ0 : 0 < κ := by
    have : P.β * (P.b / P.μ) = P.b * P.β / P.μ := by ring
    rw [hκ, this, sub_pos, lt_div_iff₀ hμ]
    linarith
  refine ⟨κ / (2 * P.β * (1 + P.σ)), by positivity, fun u hu hI0 => ?_⟩
  set ε := κ / (2 * P.β * (1 + P.σ)) with hε
  have hε0 : 0 < ε := by positivity
  by_contra hcon
  push Not at hcon
  have hclose : ∀ t, 0 ≤ t → ∀ i, |u t i - dfe P i| < ε := fun t ht i => by
    have := (dist_pi_lt_iff hε0).1 (hcon t ht) i
    rwa [Real.dist_eq] at this
  have hd0 : dfe P 0 = P.b / P.μ := rfl
  have hd2 : dfe P 2 = 0 := rfl
  have hd3 : dfe P 3 = 0 := rfl
  have hεκ : P.β * (1 + P.σ) * ε = κ / 2 := by rw [hε]; field_simp
  -- along the solution the growth rate of `I` stays above `κ / 2`
  have hrate : ∀ s, 0 ≤ s → κ / 2 ≤ P.β * u s 0 + P.σ * P.β * u s 2 - (P.γ + P.μ) := by
    intro s hs
    have h0 := (abs_lt.1 (hclose s hs 0)).1
    have h2 := (abs_lt.1 (hclose s hs 2)).1
    rw [hd0] at h0
    rw [hd2, sub_zero] at h2
    have p0 := mul_le_mul_of_nonneg_left h0.le hβ.le
    have p2 := mul_le_mul_of_nonneg_left h2.le (mul_nonneg hσ hβ.le)
    nlinarith
  set T := 2 * ε / (κ * u 0 3) with hT
  have hT0 : 0 ≤ T := by positivity
  have hint : κ / 2 * T ≤
      ∫ s in (0 : ℝ)..T, (P.β * u s 0 + P.σ * P.β * u s 2 - (P.γ + P.μ)) := by
    have hc : ContinuousOn (fun s => P.β * u s 0 + P.σ * P.β * u s 2 - (P.γ + P.μ))
        (uIcc 0 T) := by
      rw [uIcc_of_le hT0]
      have h0 := (hu.continuousOn_apply_Ici_zero hf 0).mono
        (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici 0)
      have h2 := (hu.continuousOn_apply_Ici_zero hf 2).mono
        (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici 0)
      exact ((h0.const_smul P.β).add (h2.const_smul (P.σ * P.β))).sub continuousOn_const
    calc κ / 2 * T = ∫ _ in (0 : ℝ)..T, κ / 2 := by simp; ring
      _ ≤ _ := intervalIntegral.integral_mono_on hT0 intervalIntegrable_const
          (hc.intervalIntegrable) fun s hs => hrate s hs.1
  have hgrow : u 0 3 + ε ≤ u T 3 := by
    rw [hu.infected_eq hf hT0]
    have h1 : 1 + κ / 2 * T ≤ Real.exp (κ / 2 * T) := by
      have := Real.add_one_le_exp (κ / 2 * T); linarith
    have h2 := Real.exp_le_exp.2 hint
    have h3 : u 0 3 * (1 + κ / 2 * T) = u 0 3 + ε := by
      rw [hT]; field_simp
    have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) hI0.le
    linarith
  have := (abs_lt.1 (hclose T hT0 3)).2
  rw [hd3, sub_zero] at this
  linarith

/-- **Instability of the disease-free state.** For admissible parameters, a memory kernel and
`R₀ > 1`, if every nonnegative constant history extends to a solution, then `E⁰` is not Lyapunov
stable for the solutions with nonnegative history on `[-τ, 0]`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 4, Theorem 3. -/
theorem not_isLyapunovStable_dfe (hP : P.Admissible) (hf : IsMemoryKernel f τ)
    (hR : 1 < reproductionNumber P)
    (hex : ∀ φ : Fin 4 → ℝ, (∀ i, 0 ≤ φ i) → ∃ u, IsSolution P f τ u ∧ ∀ s ≤ 0, u s = φ) :
    ¬ IsLyapunovStable (fun u => IsSolution P f τ u ∧ ∀ s ∈ Icc (-τ) 0, ∀ i, 0 ≤ u s i)
      (dfe P) := by
  obtain ⟨ε, hε, hesc⟩ := exists_escape_of_one_lt hP hf hR
  refine not_isLyapunovStable_of_escape hε fun δ hδ => ?_
  have hb := hP.b_pos; have hμ := hP.μ_pos
  set φ : Fin 4 → ℝ := ![P.b / P.μ, 0, 0, δ / 2] with hφ
  have hφnn : ∀ i, 0 ≤ φ i := by
    intro i
    fin_cases i
    · change 0 ≤ P.b / P.μ; positivity
    · exact le_rfl
    · exact le_rfl
    · change 0 ≤ δ / 2; positivity
  obtain ⟨u, hu, huφ⟩ := hex φ hφnn
  refine ⟨u, ⟨hu, fun s hs i => by rw [huφ s hs.2]; exact hφnn i⟩, fun s hs => ?_, ?_⟩
  · rw [huφ s hs, dist_pi_lt_iff hδ]
    intro i
    fin_cases i
    · change dist (P.b / P.μ) (P.b / P.μ) < δ; simpa using hδ
    · change dist (0 : ℝ) 0 < δ; simpa using hδ
    · change dist (0 : ℝ) 0 < δ; simpa using hδ
    · change dist (δ / 2) 0 < δ
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
  · exact hesc u hu (by rw [huφ 0 le_rfl]; change 0 < δ / 2; positivity)

/-- **Local asymptotic stability of the disease-free state.** For admissible parameters, a memory
kernel and `R₀ ≤ 1`, `E⁰` is locally asymptotically stable for the solutions with nonnegative
history on `[-τ, 0]`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 4, Theorems 3 and 4. -/
theorem isLocallyAsymptoticallyStable_dfe (hP : P.Admissible) (hf : IsMemoryKernel f τ)
    (hR : reproductionNumber P ≤ 1) :
    IsLocallyAsymptoticallyStable
      (fun u => IsSolution P f τ u ∧ ∀ s ∈ Icc (-τ) 0, ∀ i, 0 ≤ u s i) (dfe P) :=
  ⟨isLyapunovStable_dfe hP hf hR,
    ⟨1, one_pos, fun _ hu _ => hu.1.tendsto_dfe hP hf hR hu.2⟩⟩

end Instability

section Characteristic

/-- **Uniform memory kernel.** `f = L⁻¹ 1_(T, T + L)`, with reporting delay `T` and window `L`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 6, (7). -/
noncomputable def uniformKernel (T L : ℝ) : ℝ → ℝ := (Ioo T (T + L)).indicator fun _ => 1 / L

/-- **The uniform kernel is a memory kernel.** For `T ≥ 0` and `L > 0`, the uniform kernel is a
memory kernel with window `T + L`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 6, (7). -/
theorem isMemoryKernel_uniformKernel {T L : ℝ} (hT : 0 ≤ T) (hL : 0 < L) :
    IsMemoryKernel (uniformKernel T L) (T + L) := by
  refine ⟨fun s _ => ?_, ?_⟩
  · unfold uniformKernel
    exact Set.indicator_nonneg (fun _ _ => by positivity) s
  · rw [intervalIntegral.integral_of_le (by linarith), uniformKernel,
      integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
    have : Ioo T (T + L) ∩ Ioc 0 (T + L) = Ioo T (T + L) := by
      ext x; simp only [mem_inter_iff, mem_Ioo, mem_Ioc]
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, by linarith [h.1], h.2.le⟩
    rw [this, setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
    field_simp
    ring

/-- **Laplace transform of the uniform kernel.** For `T ≥ 0`, `L > 0` and `ζ ≠ 0`,
`∫₀^(T + L) f(a) e^(-ζ a) da = (1 - e^(-ζ L)) / (ζ L) · e^(-ζ T)`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 6, (6) with the kernel (7). -/
theorem integral_uniformKernel_mul_cexp {T L : ℝ} (hT : 0 ≤ T) (hL : 0 < L) {ζ : ℂ}
    (hζ : ζ ≠ 0) :
    ∫ a in (0 : ℝ)..T + L, (uniformKernel T L a : ℂ) * Complex.exp (-ζ * a) =
      (1 - Complex.exp (-ζ * L)) / (ζ * L) * Complex.exp (-ζ * T) := by
  have hpt : ∀ a : ℝ, (uniformKernel T L a : ℂ) * Complex.exp (-ζ * a) =
      (Ioo T (T + L)).indicator (fun a : ℝ => (1 / L : ℂ) * Complex.exp (-ζ * a)) a := by
    intro a
    by_cases h : a ∈ Ioo T (T + L)
    · simp [uniformKernel, h]
    · simp [uniformKernel, h]
  simp_rw [hpt]
  rw [intervalIntegral.integral_of_le (by linarith), integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo]
  have : Ioo T (T + L) ∩ Ioc 0 (T + L) = Ioo T (T + L) := by
    ext x; simp only [mem_inter_iff, mem_Ioo, mem_Ioc]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by linarith [h.1], h.2.le⟩
  rw [this, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_const_mul, integral_exp_mul_complex (neg_ne_zero.2 hζ)]
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  push_cast
  have e1 : Complex.exp (-ζ * (T + L)) = Complex.exp (-ζ * T) * Complex.exp (-ζ * L) := by
    rw [← Complex.exp_add]; ring_nf
  rw [e1]
  field_simp
  ring

/-- **Coefficients of the characteristic equation.** Real coefficients `A₀, A₁, A₂, A₃` of the
quartic part and `B₀, B₁, B₂` of the delayed part.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 6, (6). -/
structure CharCoeffs where
  A₀ : ℝ
  A₁ : ℝ
  A₂ : ℝ
  A₃ : ℝ
  B₀ : ℝ
  B₁ : ℝ
  B₂ : ℝ

/-- **Characteristic function for the uniform kernel.**
`ζ⁴ + A₃ ζ³ + A₂ ζ² + A₁ ζ + A₀ + (B₂ ζ² + B₁ ζ + B₀) (1 - e^(-ζ L)) / (ζ L) · e^(-ζ T)` (with
Lean's `x / 0 = 0` at `ζ = 0`).

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 6, (6) with the kernel (7). -/
noncomputable def charFun (c : CharCoeffs) (L T : ℝ) (ζ : ℂ) : ℂ :=
  ζ ^ 4 + c.A₃ * ζ ^ 3 + c.A₂ * ζ ^ 2 + c.A₁ * ζ + c.A₀ +
    (c.B₂ * ζ ^ 2 + c.B₁ * ζ + c.B₀) * ((1 - Complex.exp (-ζ * L)) / (ζ * L)) *
      Complex.exp (-ζ * T)

/-- **Crossing function `K`.**
`K(x) = x⁵ + c₄ x⁴ + c₃ x³ + c₂ x² + c₁ x + (r₂ x² + r₁ x + r₀) (1 - cos (√x L))` with
`c₄ = A₃² - 2 A₂`, `c₃ = A₂² + 2 A₀ - 2 A₁ A₃`, `c₂ = A₁² - 2 A₀ A₂`, `c₁ = A₀²`,
`r₂ = -2 B₂² / L²`, `r₁ = -2 (B₁² - 2 B₀ B₂) / L²` and `r₀ = -2 B₀² / L²`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 6, (10). -/
noncomputable def crossingFun (c : CharCoeffs) (L x : ℝ) : ℝ :=
  x ^ 5 + (c.A₃ ^ 2 - 2 * c.A₂) * x ^ 4 + (c.A₂ ^ 2 + 2 * c.A₀ - 2 * c.A₁ * c.A₃) * x ^ 3 +
    (c.A₁ ^ 2 - 2 * c.A₀ * c.A₂) * x ^ 2 + c.A₀ ^ 2 * x +
    (-2 * c.B₂ ^ 2 / L ^ 2 * x ^ 2 - 2 * (c.B₁ ^ 2 - 2 * c.B₀ * c.B₂) / L ^ 2 * x -
      2 * c.B₀ ^ 2 / L ^ 2) * (1 - Real.cos (Real.sqrt x * L))

private theorem normSq_poly (c : CharCoeffs) (w : ℝ) :
    Complex.normSq ((w * Complex.I) ^ 4 + c.A₃ * (w * Complex.I) ^ 3 + c.A₂ * (w * Complex.I) ^ 2 +
      c.A₁ * (w * Complex.I) + c.A₀) =
      (w ^ 4 - c.A₂ * w ^ 2 + c.A₀) ^ 2 + (c.A₁ * w - c.A₃ * w ^ 3) ^ 2 := by
  have : (w * Complex.I) ^ 4 + c.A₃ * (w * Complex.I) ^ 3 + c.A₂ * (w * Complex.I) ^ 2 +
      c.A₁ * (w * Complex.I) + c.A₀ =
      ⟨w ^ 4 - c.A₂ * w ^ 2 + c.A₀, c.A₁ * w - c.A₃ * w ^ 3⟩ := by
    apply Complex.ext <;> simp [pow_succ] <;> ring
  rw [this, Complex.normSq_mk]
  ring

private theorem normSq_delayPoly (c : CharCoeffs) (w : ℝ) :
    Complex.normSq (c.B₂ * (w * Complex.I) ^ 2 + c.B₁ * (w * Complex.I) + c.B₀) =
      (c.B₀ - c.B₂ * w ^ 2) ^ 2 + c.B₁ ^ 2 * w ^ 2 := by
  have : (c.B₂ * (w * Complex.I) ^ 2 + c.B₁ * (w * Complex.I) + c.B₀ : ℂ) =
      ⟨c.B₀ - c.B₂ * w ^ 2, c.B₁ * w⟩ := by
    apply Complex.ext
    · simp [pow_succ]; ring
    · simp [pow_succ]
  rw [this, Complex.normSq_mk]
  ring

private theorem one_sub_cexp_eq (w L : ℝ) :
    1 - Complex.exp (-(w * Complex.I) * L) =
      ⟨1 - Real.cos (w * L), Real.sin (w * L)⟩ := by
  have : -(w * Complex.I) * L = ((-(w * L) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this]
  apply Complex.ext
  · rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  · rw [Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring

private theorem normSq_one_sub_cexp (w L : ℝ) :
    Complex.normSq (1 - Complex.exp (-(w * Complex.I) * L)) = 2 * (1 - Real.cos (w * L)) := by
  rw [one_sub_cexp_eq, Complex.normSq_mk]
  nlinarith [Real.sin_sq_add_cos_sq (w * L)]

/-- **`K` compares the two parts of the characteristic function on the imaginary axis.** For `w > 0`
and `L > 0`, `K(w²) = w² (‖P₁(i w)‖² - ‖P₂(i w)‖²)`, where `P₁` is the quartic part and
`P₂(ζ) = (B₂ ζ² + B₁ ζ + B₀) (1 - e^(-ζ L)) / (ζ L)`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 6, proof of Proposition 7, (11) and
(12). -/
theorem crossingFun_sq (c : CharCoeffs) {w L : ℝ} (hw : 0 < w) (hL : 0 < L) :
    crossingFun c L (w ^ 2) = w ^ 2 *
      (‖(w * Complex.I) ^ 4 + c.A₃ * (w * Complex.I) ^ 3 + c.A₂ * (w * Complex.I) ^ 2 +
          c.A₁ * (w * Complex.I) + c.A₀‖ ^ 2 -
        ‖(c.B₂ * (w * Complex.I) ^ 2 + c.B₁ * (w * Complex.I) + c.B₀) *
          ((1 - Complex.exp (-(w * Complex.I) * L)) / (w * Complex.I * L))‖ ^ 2) := by
  rw [Complex.sq_norm, Complex.sq_norm, normSq_poly, map_mul, map_div₀, normSq_delayPoly,
    normSq_one_sub_cexp]
  have h1 : Complex.normSq (w * Complex.I * L) = w ^ 2 * L ^ 2 := by
    rw [map_mul, map_mul, Complex.normSq_ofReal, Complex.normSq_ofReal, Complex.normSq_I]
    ring
  rw [h1, crossingFun, Real.sqrt_sq hw.le]
  field_simp
  ring

/-- **Purely imaginary roots of the characteristic function.** For `w > 0`, `L > 0` and
`(B₂ (i w)² + B₁ (i w) + B₀) (1 - e^(-i w L)) ≠ 0`, `K(w²) = 0` iff there is `T* > 0` such that, for
every `T > 0`, `i w` is a root of `charFun c L T` iff `T = T* + 2 n π / w` for some `n ∈ ℕ`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 6, Proposition 7. -/
theorem crossingFun_eq_zero_iff {c : CharCoeffs} {w L : ℝ} (hw : 0 < w) (hL : 0 < L)
    (hB : (c.B₂ * (w * Complex.I) ^ 2 + c.B₁ * (w * Complex.I) + c.B₀) *
      (1 - Complex.exp (-(w * Complex.I) * L)) ≠ 0) :
    crossingFun c L (w ^ 2) = 0 ↔
      ∃ T₀ > 0, ∀ T > 0,
        (charFun c L T (w * Complex.I) = 0 ↔ ∃ n : ℕ, T = T₀ + 2 * n * π / w) := by
  set ζ : ℂ := w * Complex.I with hζdef
  set P₁ : ℂ := ζ ^ 4 + c.A₃ * ζ ^ 3 + c.A₂ * ζ ^ 2 + c.A₁ * ζ + c.A₀ with hP₁
  set P₂ : ℂ := (c.B₂ * ζ ^ 2 + c.B₁ * ζ + c.B₀) * ((1 - Complex.exp (-ζ * L)) / (ζ * L))
    with hP₂def
  have hζ : ζ ≠ 0 := by simp [ζ, hw.ne']
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hP₂ : P₂ ≠ 0 := by
    have : P₂ = (c.B₂ * ζ ^ 2 + c.B₁ * ζ + c.B₀) * (1 - Complex.exp (-ζ * L)) / (ζ * L) := by
      rw [hP₂def, mul_div_assoc]
    rw [this]
    exact div_ne_zero hB (mul_ne_zero hζ hLc)
  have hchar : ∀ T : ℝ, charFun c L T ζ = P₁ + P₂ * Complex.exp (-ζ * T) := fun T => by
    simp only [charFun, hP₁, hP₂def]
  have hK : crossingFun c L (w ^ 2) = w ^ 2 * (‖P₁‖ ^ 2 - ‖P₂‖ ^ 2) := crossingFun_sq c hw hL
  have hnormexp : ∀ T : ℝ, ‖Complex.exp (-ζ * T)‖ = 1 := by
    intro T
    have : -ζ * T = ((-(w * T) : ℝ) : ℂ) * Complex.I := by simp only [hζdef]; push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  constructor
  · intro h0
    have hn : ‖P₁‖ = ‖P₂‖ := by
      have h2 : ‖P₁‖ ^ 2 = ‖P₂‖ ^ 2 := by
        rw [hK] at h0
        have := (mul_eq_zero.1 h0).resolve_left (by positivity)
        linarith
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
    set q := -P₁ / P₂ with hqdef
    have hq : ‖q‖ = 1 := by
      rw [hqdef, norm_div, norm_neg, hn, div_self (norm_ne_zero_iff.2 hP₂)]
    set φ := Complex.arg q with hφ
    have hqexp : q = Complex.exp (φ * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I q
      rw [hq, Complex.ofReal_one, one_mul] at this
      exact this.symm
    have hroot : ∀ T : ℝ, charFun c L T ζ = 0 ↔ ∃ k : ℤ, w * T = -φ + 2 * π * k := by
      intro T
      rw [hchar]
      constructor
      · intro h
        have he : Complex.exp (-ζ * T) = Complex.exp (φ * Complex.I) := by
          rw [← hqexp, hqdef, eq_div_iff hP₂]
          linear_combination h
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
        refine ⟨-k, ?_⟩
        have := congrArg Complex.im hk
        simp [ζ] at this
        push_cast
        linarith
      · rintro ⟨k, hk⟩
        have he : Complex.exp (-ζ * T) = q := by
          rw [hqexp, Complex.exp_eq_exp_iff_exists_int]
          refine ⟨-k, ?_⟩
          apply Complex.ext
          · simp [ζ]
          · simp [ζ]
            linarith
        rw [he, hqdef]
        field_simp
        ring
    have hπ := Real.pi_pos
    set k₀ : ℤ := ⌊φ / (2 * π)⌋ + 1 with hk₀
    have hk₀lt : φ / (2 * π) < k₀ := by
      rw [hk₀]; push_cast; exact Int.lt_floor_add_one _
    have hk₀pos : 0 < -φ + 2 * π * k₀ := by
      rw [div_lt_iff₀ (by positivity)] at hk₀lt
      linarith
    refine ⟨(-φ + 2 * π * k₀) / w, by positivity, fun T hT => ?_⟩
    rw [hroot]
    constructor
    · rintro ⟨k, hk⟩
      have hkpos : φ / (2 * π) < k := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      have hkk : k₀ ≤ k := by
        rw [hk₀]
        have := Int.floor_le (φ / (2 * π))
        have : ⌊φ / (2 * π)⌋ < k := by
          rw [Int.floor_lt]; exact hkpos
        omega
      refine ⟨(k - k₀).toNat, ?_⟩
      have hcast : ((k - k₀).toNat : ℝ) = (k : ℝ) - k₀ := by
        have : ((k - k₀).toNat : ℤ) = k - k₀ := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [hcast]
      field_simp
      linarith
    · rintro ⟨n, rfl⟩
      refine ⟨k₀ + n, ?_⟩
      push_cast
      field_simp
      ring
  · rintro ⟨T₀, hT₀, hiff⟩
    have h0 : charFun c L T₀ ζ = 0 := (hiff T₀ hT₀).2 ⟨0, by simp⟩
    rw [hchar] at h0
    have hn : ‖P₁‖ = ‖P₂‖ := by
      have : P₁ = -(P₂ * Complex.exp (-ζ * T₀)) := by linear_combination h0
      rw [this, norm_neg, norm_mul, hnormexp, mul_one]
    rw [hK, hn, sub_self, mul_zero]

/-- **Conjugate symmetry of the characteristic function.**
`charFun c L T (conj ζ) = conj (charFun c L T ζ)`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 6, Proposition 7 (the pair `±i w`). -/
theorem charFun_conj (c : CharCoeffs) (L T : ℝ) (ζ : ℂ) :
    charFun c L T ((starRingEnd ℂ) ζ) = (starRingEnd ℂ) (charFun c L T ζ) := by
  simp [charFun, map_add, map_mul, map_div₀, map_sub, map_pow, ← Complex.exp_conj]

/-- **Purely imaginary root pairs of the characteristic function.** For `w > 0`, `L > 0` and
`(B₂ (i w)² + B₁ (i w) + B₀) (1 - e^(-i w L)) ≠ 0`, `K(w²) = 0` iff there is `T* > 0` such that,
for every `T > 0`, `± i w` are both roots of `charFun c L T` iff `T = T* + 2 n π / w` for some
`n ∈ ℕ`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 6, Proposition 7. -/
theorem crossingFun_eq_zero_iff_pair {c : CharCoeffs} {w L : ℝ} (hw : 0 < w) (hL : 0 < L)
    (hB : (c.B₂ * (w * Complex.I) ^ 2 + c.B₁ * (w * Complex.I) + c.B₀) *
      (1 - Complex.exp (-(w * Complex.I) * L)) ≠ 0) :
    crossingFun c L (w ^ 2) = 0 ↔
      ∃ T₀ > 0, ∀ T > 0,
        (charFun c L T (w * Complex.I) = 0 ∧ charFun c L T (-(w * Complex.I)) = 0 ↔
          ∃ n : ℕ, T = T₀ + 2 * n * π / w) := by
  have hconj : (starRingEnd ℂ) ((w : ℂ) * Complex.I) = -((w : ℂ) * Complex.I) := by
    simp [Complex.conj_ofReal]
  have key : ∀ T : ℝ, charFun c L T (-((w : ℂ) * Complex.I)) = 0 ↔
      charFun c L T ((w : ℂ) * Complex.I) = 0 := by
    intro T
    rw [← hconj, charFun_conj, map_eq_zero]
  rw [crossingFun_eq_zero_iff hw hL hB]
  simp only [key, and_self]

end Characteristic

end Domains.Biology.Epidemiology.MemoryDrivenSVQI
