/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

open Filter Set
open scoped Topology

namespace WantedExt.Biology.Epidemiology.NonautonomousSIQRWanted

/-- A solution of the nonautonomous SIQR model with general incidence `φ` on `[0, ∞)`:

`S' = Λ - φ(t, S, R, Q, I) - d S`,
`I' = φ(t, S, R, Q, I) - (γ + σ + d + α₁) I`,
`Q' = σ I - (d + α₂ + ε) Q`,
`R' = γ I + ε Q - d R`,

with recruitment `Λ`, natural mortality `d`, recovery `γ`, removal to quarantine `σ`, disease
deaths `α₁` of infectives and `α₂` of the quarantined, and release `ε` from quarantine. -/
structure IsSolution (Λ d γ σ α₁ α₂ ε : ℝ → ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (S I Q R : ℝ → ℝ) : Prop where
  hS : ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt S (Λ t - φ t (S t) (R t) (Q t) (I t) - d t * S t) (Ici t) t
  hI : ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt I (φ t (S t) (R t) (Q t) (I t) - (γ t + σ t + d t + α₁ t) * I t) (Ici t) t
  hQ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt Q (σ t * I t - (d t + α₂ t + ε t) * Q t) (Ici t) t
  hR : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt R (γ t * I t + ε t * Q t - d t * R t) (Ici t) t

/-- The rates are continuous, bounded and nonnegative on `[0, ∞)`, and the averages of `d` and
`Λ` over windows of some fixed lengths `ω_d, ω_Λ > 0` are eventually bounded away from zero. -/
structure RateConditions (Λ d γ σ α₁ α₂ ε : ℝ → ℝ) : Prop where
  continuous : ∀ f ∈ [Λ, d, γ, σ, α₁, α₂, ε], ContinuousOn f (Ici 0)
  bounded : ∀ f ∈ [Λ, d, γ, σ, α₁, α₂, ε], Bornology.IsBounded (f '' Ici 0)
  nonneg : ∀ f ∈ [Λ, d, γ, σ, α₁, α₂, ε], ∀ t ∈ Ici (0 : ℝ), 0 ≤ f t
  death : ∃ ω > 0, 0 < liminf (fun t => ∫ s in t..(t + ω), d s) atTop
  recruitment : ∃ ω > 0, 0 < liminf (fun t => ∫ s in t..(t + ω), Λ s) atTop

/-- The absorbing region at level `δ`: nonnegative states `(S, R, Q, I)` whose total is at most
`Λsup / dinf + δ`, which every solution enters (Proposition 1 of the source). The page names
this region without repeating its definition. -/
def absorbing (Λsup dinf δ : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2.1 ∧ 0 ≤ z.2.2.1 ∧ 0 ≤ z.2.2.2 ∧
    z.1 + z.2.1 + z.2.2.1 + z.2.2.2 ≤ Λsup / dinf + δ}

/-- The incidence hypotheses (H1)–(H4) of the page, for an incidence `φ` continuous and
nonnegative, with the absorbing region taken at level `δ₀` and the thresholds of (H3) at
level `δ₁`. -/
structure IncidenceHypotheses (φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (Λsup dinf δ₀ δ₁ : ℝ) : Prop where
  nonneg : ∀ t S R Q I, 0 ≤ φ t S R Q I
  /-- (H1) `S ↦ φ(t, S, R, Q, I)` is nondecreasing. -/
  h1mono : ∀ t R Q I, Monotone (fun S => φ t S R Q I)
  /-- (H1) `φ(t, 0, R, Q, I) = 0`. -/
  h1zero : ∀ t R Q I, φ t 0 R Q I = 0
  /-- (H2) on the absorbing region, `φ` is Lipschitz in `S` with constant `K_θ I` where
  `S ≥ θ`. -/
  h2 : ∀ θ > 0, ∃ K, ∀ t, ∀ S₁ S₂ R Q I, θ ≤ S₁ → θ ≤ S₂ →
    (S₁, R, Q, I) ∈ absorbing Λsup dinf δ₀ → (S₂, R, Q, I) ∈ absorbing Λsup dinf δ₀ →
    |φ t S₁ R Q I - φ t S₂ R Q I| ≤ K * |S₁ - S₂| * I
  /-- (H3) `⨅_{0 < τ < 3δ₁} φ(t, S, 0, 0, τ)/τ ≤ φ(t, S, R, Q, I)/I < N` for `R, Q, I ∈ (0, δ₁)`. -/
  h3 : ∃ N > 0, ∀ t S R Q I, R ∈ Ioo 0 δ₁ → Q ∈ Ioo 0 δ₁ → I ∈ Ioo 0 δ₁ →
    (⨅ τ : Ioo (0 : ℝ) (3 * δ₁), φ t S 0 0 (τ : ℝ) / (τ : ℝ)) ≤ φ t S R Q I / I ∧
      φ t S R Q I / I < N
  /-- (H4) `φ(t, S, R, Q, I)/I ≤ limsup_{δ → 0} φ(t, S, 0, 0, δ)/δ < ∞`. -/
  h4 : ∀ t S R Q I, 0 < I →
    φ t S R Q I / I ≤ limsup (fun δ => φ t S 0 0 δ / δ) (𝓝[>] (0 : ℝ))

/-- The total-population equation `x' = Λ(t) - d(t) x` of the model without disease. -/
def IsTotalSolution (Λ d : ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (Λ t - d t * x t) (Ici t) t

/-- `b_δ(t, x) = φ(t, x, 0, 0, δ)/δ - (γ(t) + σ(t) + d(t) + α₁(t))`. -/
noncomputable def bDelta (d γ σ α₁ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (δ t x : ℝ) : ℝ :=
  φ t x 0 0 δ / δ - (γ t + σ t + d t + α₁ t)

/-- `r_p(λ) = liminf_{t → ∞} ∫_t^{t+λ} liminf_{δ → 0} b_δ(s, x(s)) ds`. -/
noncomputable def rP (d γ σ α₁ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (x : ℝ → ℝ) (lam : ℝ) : ℝ :=
  liminf (fun t => ∫ s in t..(t + lam),
    liminf (fun δ => bDelta d γ σ α₁ φ δ s (x s)) (𝓝[>] (0 : ℝ))) atTop

/-- `r_e(λ) = limsup_{t → ∞} ∫_t^{t+λ} limsup_{δ → 0} b_δ(s, x(s)) ds`. -/
noncomputable def rE (d γ σ α₁ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (x : ℝ → ℝ) (lam : ℝ) : ℝ :=
  limsup (fun t => ∫ s in t..(t + lam),
    limsup (fun δ => bDelta d γ σ α₁ φ δ s (x s)) (𝓝[>] (0 : ℝ))) atTop

/-- The infectives are permanent: two bounds `0 < m₁ < m₂`, the same for every solution with
positive initial data, trap `I` between them in the limit. -/
def Permanent (Λ d γ σ α₁ α₂ ε : ℝ → ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ m₁ m₂ : ℝ, 0 < m₁ ∧ m₁ < m₂ ∧ ∀ S I Q R : ℝ → ℝ,
    IsSolution Λ d γ σ α₁ α₂ ε φ S I Q R → 0 < S 0 → 0 < I 0 → 0 < Q 0 → 0 < R 0 →
      m₁ < liminf I atTop ∧ limsup I atTop < m₂

/-- The infectives go extinct: `I(t) → 0` for every solution with nonnegative initial data. -/
def Extinct (Λ d γ σ α₁ α₂ ε : ℝ → ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ S I Q R : ℝ → ℝ, IsSolution Λ d γ σ α₁ α₂ ε φ S I Q R →
    0 ≤ S 0 → 0 ≤ I 0 → 0 ≤ Q 0 → 0 ≤ R 0 → Tendsto I atTop (𝓝 0)

/-- Every disease-free solution `(x(t), 0, 0, 0)` attracts every solution of the model. -/
def DiseaseFreeGloballyAttractive (Λ d γ σ α₁ α₂ ε : ℝ → ℝ)
    (φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x : ℝ → ℝ, IsTotalSolution Λ d x → 0 < x 0 →
    ∀ S I Q R : ℝ → ℝ, IsSolution Λ d γ σ α₁ α₂ ε φ S I Q R →
      0 ≤ S 0 → 0 ≤ I 0 → 0 ≤ Q 0 → 0 ≤ R 0 →
        Tendsto (fun t => (S t - x t, I t, Q t, R t)) atTop (𝓝 (0, 0, 0, 0))

/-- **Permanence and extinction thresholds of the nonautonomous SIQR model.**

For rates satisfying `RateConditions`, an incidence satisfying `IncidenceHypotheses`, any
solution `x` of the total-population equation `x' = Λ(t) - d(t) x` with `x(0) > 0` and any
`λ > 0`, put `R_p(λ) = exp (r_p(λ))` and `R_e(λ) = exp (r_e(λ))` for the averaged growth rates
`r_p` and `r_e` of `rP` and `rE`. These numbers do not depend on the solution `x` chosen. Then:

1. if `R_p(λ) > 1` for some `λ > 0`, the infectives are permanent;
2. if `R_e(λ) < 1` for some `λ > 0`, the infectives go extinct and every disease-free solution
   `(x(t), 0, 0, 0)` is globally attractive.

**Autonomous rates.** With constant rates and an incidence `φ(t, S, R, Q, I) = φ₀(S, R, Q, I)`,
the thresholds are `R_p^AUT = liminf_{δ → 0} φ₀(Λ/d, 0, 0, δ) / (δ (γ + σ + d + α₁))` and
`R_e^AUT` with `limsup`: the infectives are permanent if `R_p^AUT > 1` and go extinct if
`R_e^AUT < 1`. For mass-action incidence `φ₀ = β S I` both equal `β Λ / (d (γ + σ + d + α₁))`;
for standard incidence `β S I / (S + I + Q + R)` and for quarantine-adjusted incidence
`β S I / (S + I + R)` both equal `β / (γ + σ + d + α₁)`. For `φ₀ = S I^p / (1 + a I^q)` with
`p < 1`, `a ≥ 0` and `q > 0` the infectives are permanent whatever the rates are.

**Asymptotically autonomous rates.** If the rates converge to constants and
`φ(t, S, R, Q, I) → φ₀(S, R, Q, I)` for every state, with `φ₀` continuous, the right-hand sides
converging uniformly on every compact subset of `[0, ∞)⁴` and both locally Lipschitz in
`(S, R, Q, I)`, then the autonomous thresholds of the limit system decide: permanence if
`R_p^AUT > 1`, extinction if `R_e^AUT < 1`.

**Periodic rates.** If `Λ` and `d` are constant and the other rates and `φ` are `T`-periodic in
`t`, then the infectives are permanent if
`(1/T) ∫_0^T liminf_{δ → 0} φ(s, Λ/d, 0, 0, δ)/δ ds > γ̄ + σ̄ + d + ᾱ₁` and go extinct if the
inequality with `limsup` in place of `liminf` is reversed, where `f̄ = (1/T) ∫_0^T f`. -/
theorem_wanted nonautonomous_siqr_permanence_extinction
    (Λ d γ σ α₁ α₂ ε : ℝ → ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (Λsup dinf δ₀ δ₁ : ℝ) (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hrates : RateConditions Λ d γ σ α₁ α₂ ε)
    (hφ : IncidenceHypotheses φ Λsup dinf δ₀ δ₁)
    (hΛsup : IsLUB (Λ '' Ici 0) Λsup) (hdinf : IsGLB (d '' Ici 0) dinf) :
    (∀ x y : ℝ → ℝ, IsTotalSolution Λ d x → IsTotalSolution Λ d y → 0 < x 0 → 0 < y 0 →
        ∀ lam > 0, rP d γ σ α₁ φ x lam = rP d γ σ α₁ φ y lam ∧
          rE d γ σ α₁ φ x lam = rE d γ σ α₁ φ y lam) ∧
      (∀ x : ℝ → ℝ, IsTotalSolution Λ d x → 0 < x 0 →
        ((∃ lam > 0, 1 < Real.exp (rP d γ σ α₁ φ x lam)) →
            Permanent Λ d γ σ α₁ α₂ ε φ) ∧
          ((∃ lam > 0, Real.exp (rE d γ σ α₁ φ x lam) < 1) →
            Extinct Λ d γ σ α₁ α₂ ε φ ∧
              DiseaseFreeGloballyAttractive Λ d γ σ α₁ α₂ ε φ)) ∧
      (∀ cΛ cd cγ cσ cα₁ cα₂ cε : ℝ, ∀ φ₀ : ℝ → ℝ → ℝ → ℝ → ℝ,
        Λ = Function.const ℝ cΛ → d = Function.const ℝ cd → γ = Function.const ℝ cγ →
        σ = Function.const ℝ cσ → α₁ = Function.const ℝ cα₁ → α₂ = Function.const ℝ cα₂ →
        ε = Function.const ℝ cε → (∀ t S R Q I, φ t S R Q I = φ₀ S R Q I) →
        (1 < liminf (fun δ => φ₀ (cΛ / cd) 0 0 δ / (δ * (cγ + cσ + cd + cα₁))) (𝓝[>] (0 : ℝ)) →
            Permanent Λ d γ σ α₁ α₂ ε φ) ∧
          (limsup (fun δ => φ₀ (cΛ / cd) 0 0 δ / (δ * (cγ + cσ + cd + cα₁))) (𝓝[>] (0 : ℝ)) < 1 →
            Extinct Λ d γ σ α₁ α₂ ε φ ∧ DiseaseFreeGloballyAttractive Λ d γ σ α₁ α₂ ε φ) ∧
          (∀ β : ℝ, (∀ S R Q I, φ₀ S R Q I = β * S * I) →
            liminf (fun δ => φ₀ (cΛ / cd) 0 0 δ / (δ * (cγ + cσ + cd + cα₁))) (𝓝[>] (0 : ℝ)) =
              β * cΛ / (cd * (cγ + cσ + cd + cα₁)) ∧
            limsup (fun δ => φ₀ (cΛ / cd) 0 0 δ / (δ * (cγ + cσ + cd + cα₁))) (𝓝[>] (0 : ℝ)) =
              β * cΛ / (cd * (cγ + cσ + cd + cα₁))) ∧
          (∀ β : ℝ, ((∀ S R Q I, φ₀ S R Q I = β * S * I / (S + I + Q + R)) ∨
              (∀ S R Q I, φ₀ S R Q I = β * S * I / (S + I + R))) →
            liminf (fun δ => φ₀ (cΛ / cd) 0 0 δ / (δ * (cγ + cσ + cd + cα₁))) (𝓝[>] (0 : ℝ)) =
              β / (cγ + cσ + cd + cα₁) ∧
            limsup (fun δ => φ₀ (cΛ / cd) 0 0 δ / (δ * (cγ + cσ + cd + cα₁))) (𝓝[>] (0 : ℝ)) =
              β / (cγ + cσ + cd + cα₁)) ∧
          (∀ p a q : ℝ, p < 1 → 0 ≤ a → 0 < q →
            (∀ S R Q I, φ₀ S R Q I = S * I ^ p / (1 + a * I ^ q)) →
            Permanent Λ d γ σ α₁ α₂ ε φ)) ∧
      (∀ φ₀ : ℝ → ℝ → ℝ → ℝ → ℝ, ∀ cΛ cd cγ cσ cα₁ cα₂ cε : ℝ,
        Tendsto Λ atTop (𝓝 cΛ) → Tendsto d atTop (𝓝 cd) → Tendsto γ atTop (𝓝 cγ) →
        Tendsto σ atTop (𝓝 cσ) → Tendsto α₁ atTop (𝓝 cα₁) → Tendsto α₂ atTop (𝓝 cα₂) →
        Tendsto ε atTop (𝓝 cε) →
        (∀ S R Q I, Tendsto (fun t => φ t S R Q I) atTop (𝓝 (φ₀ S R Q I))) →
        Continuous (fun z : ℝ × ℝ × ℝ × ℝ => φ₀ z.1 z.2.1 z.2.2.1 z.2.2.2) →
        (∀ K ⊆ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)), IsCompact K →
          TendstoUniformlyOn (fun t z => φ t z.1 z.2.1 z.2.2.1 z.2.2.2)
            (fun z : ℝ × ℝ × ℝ × ℝ => φ₀ z.1 z.2.1 z.2.2.1 z.2.2.2) atTop K) →
        (1 < liminf (fun δ => φ₀ (cΛ / cd) 0 0 δ / (δ * (cγ + cσ + cd + cα₁))) (𝓝[>] (0 : ℝ)) →
            Permanent Λ d γ σ α₁ α₂ ε φ) ∧
          (limsup (fun δ => φ₀ (cΛ / cd) 0 0 δ / (δ * (cγ + cσ + cd + cα₁))) (𝓝[>] (0 : ℝ)) < 1 →
            Extinct Λ d γ σ α₁ α₂ ε φ ∧ DiseaseFreeGloballyAttractive Λ d γ σ α₁ α₂ ε φ)) ∧
      (∀ T cΛ cd : ℝ, 0 < T → Λ = Function.const ℝ cΛ → d = Function.const ℝ cd →
        (∀ t, γ (t + T) = γ t) → (∀ t, σ (t + T) = σ t) → (∀ t, α₁ (t + T) = α₁ t) →
        (∀ t, α₂ (t + T) = α₂ t) → (∀ t, ε (t + T) = ε t) →
        (∀ t S R Q I, φ (t + T) S R Q I = φ t S R Q I) →
        ((∫ s in (0 : ℝ)..T, liminf (fun δ => φ s (cΛ / cd) 0 0 δ / δ) (𝓝[>] (0 : ℝ))) / T >
            (∫ s in (0 : ℝ)..T, (γ s + σ s + α₁ s)) / T + cd →
          Permanent Λ d γ σ α₁ α₂ ε φ) ∧
          ((∫ s in (0 : ℝ)..T, limsup (fun δ => φ s (cΛ / cd) 0 0 δ / δ) (𝓝[>] (0 : ℝ))) / T <
              (∫ s in (0 : ℝ)..T, (γ s + σ s + α₁ s)) / T + cd →
            Extinct Λ d γ σ α₁ α₂ ε φ ∧ DiseaseFreeGloballyAttractive Λ d γ σ α₁ α₂ ε φ))

end WantedExt.Biology.Epidemiology.NonautonomousSIQRWanted
