/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.ProductMeasure
public import MathlibExt.Probability.Martingale.FunctionalCLT

/-!
# Fluctuations of an SIS-type epidemic with varying infectivity and waning immunity

Each of `N` individuals, after its `i`-th infection, has a random infectivity function `λ_{k,i}` and
a random susceptibility function `γ_{k,i}` of the time since that infection, with infectivity ending
before susceptibility starts. Individual `k` is infected at rate `γ_{k,i}(ς) F̄^N(t)`, where `ς` is
the time since its last infection and `F̄^N` the mean infectivity. A profile is a mark `e` of a
measurable space `E`, with infectivity `lam e` and susceptibility `γ e`; the initial profiles have
law `μ₀` and the post-infection profiles law `μ`. The infection times of an individual are given by
its marks `(e_i, θ_i)`: the next infection happens when the hazard `∫ γ(e_i, r - τ_i) F̄(r) dr`
reaches the threshold `θ_i` (the thresholds are standard exponential variables, which gives the
same law as infection by a Poisson random measure with thinning).

The mean susceptibility `S̄^N` and mean infectivity `F̄^N` converge to the solution `(S̄, F̄)` of a
Volterra system, and the proportions of uninfected and infected individuals to explicit limits; the
fluctuations `√N (S̄^N - S̄, F̄^N - F̄)` converge in distribution in `D²` to the solution of a
linear Volterra system driven by a continuous Gaussian process whose covariance is the covariance
of the state of one individual who is infected at rate `γ F̄`.

## Main definitions

* `duration`: the infectious period `η(e) = sup {t > 0 : λ(e, t) > 0}`;
* `infectedFraction`, `uninfectedFraction`: the proportions of infected and uninfected individuals;
* `barU`, `barI`: the limits of the proportions of uninfected and infected individuals;
* `fluctuation`: the rescaled difference `√N (X^N - X)`;
* `limitInfectionTimes`, `limitState`, `limitCov`: the infection times and the state of one
  individual with the deterministic force `F̄`, and the covariance of its susceptibility and
  infectivity at two times;
* `SolvesFluctuationSystem`: the linear Volterra system satisfied by the limit of the fluctuations;
* `FluctuationAssumptions`: the assumptions that make the fluctuations tight;
* `toSkorokhod`: the path of a function in `D([0, T])`.

## References

* A.-B. Zotsa-Ngoufack, *Functional central limit theorems for epidemic models with varying
  infectivity and waning immunity*, ESAIM: Probability and Statistics 29 (2025) 45–112,
  doi:10.1051/ps/2024015 (arXiv:2311.02260): Section 2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Domains.Biology.Epidemiology.VaryingInfectivityFluctuations

variable {E : Type*} [MeasurableSpace E]

/-- **The infectious period** `η(e) = sup {t > 0 : λ(e, t) > 0}` of the profile with mark `e`
(`0` if the infectivity vanishes, `∞` if it is positive at arbitrarily large times). -/
noncomputable def duration (lam : E → ℝ → ℝ) (e : E) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t ∧ 0 < lam e t), ENNReal.ofReal t

section Population

variable {Ω : Type*}

/-- **The proportion of infected individuals** at time `t`: the individuals `k` whose time since
their last infection `ς_k(t) = t - τ_{k, B_k(t)}` is less than the infectious period of the
profile of that infection (`marks k i = (e_{k,i}, θ_{k,i})`, `B N k ω t` the number of infections
of `k` by time `t` and `τ N k i ω` the time of its `i`-th infection). -/
noncomputable def infectedFraction (lam : E → ℝ → ℝ) (marks : ℕ → ℕ → Ω → E × ℝ)
    (B : (N : ℕ) → Fin N → Ω → ℝ → ℕ) (τ : (N : ℕ) → Fin N → ℕ → Ω → ℝ≥0∞) (N : ℕ) (ω : Ω)
    (t : ℝ) : ℝ :=
  (∑ k : Fin N, if ENNReal.ofReal (t - (τ N k (B N k ω t) ω).toReal) <
      duration lam (marks k.val (B N k ω t) ω).1 then (1 : ℝ) else 0) / N

/-- **The proportion of uninfected individuals** at time `t`: the individuals whose time since the
last infection is at least the infectious period. -/
noncomputable def uninfectedFraction (lam : E → ℝ → ℝ) (marks : ℕ → ℕ → Ω → E × ℝ)
    (B : (N : ℕ) → Fin N → Ω → ℝ → ℕ) (τ : (N : ℕ) → Fin N → ℕ → Ω → ℝ≥0∞) (N : ℕ) (ω : Ω)
    (t : ℝ) : ℝ :=
  (∑ k : Fin N, if duration lam (marks k.val (B N k ω t) ω).1 ≤
      ENNReal.ofReal (t - (τ N k (B N k ω t) ω).toReal) then (1 : ℝ) else 0) / N

end Population

/-- **The limit of the proportion of infected individuals**, for the limit `x = (S̄, F̄)` of the
mean susceptibility and infectivity:
`Ī(t) = P(η₀ > t) + ∫₀ᵗ P(η > t - s) S̄(s) F̄(s) ds`, where `η₀` and `η` are the infectious
periods of the initial and of the post-infection profiles. (This is
`Ī(0) F₀ᶜ(t) + ∫₀ᵗ Fᶜ(t - s) S̄ F̄` with `Ī(0) = P(η₀ > 0)` and `F₀ᶜ(t) = P(η₀ > t | η₀ > 0)`.) -/
noncomputable def barI (μ₀ μ : Measure E) (lam : E → ℝ → ℝ) (x : ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  (μ₀ {e | ENNReal.ofReal t < duration lam e}).toReal +
    ∫ s in (0 : ℝ)..t,
      (μ {e | ENNReal.ofReal (t - s) < duration lam e}).toReal * (x s).1 * (x s).2

/-- **The limit of the proportion of uninfected individuals**:
`Ū(t) = E[1{t ≥ η₀} exp(-∫₀ᵗ γ₀ F̄)] +
∫₀ᵗ E[1{t - s ≥ η} exp(-∫ₛᵗ γ(r - s) F̄(r) dr)] S̄(s) F̄(s) ds`. -/
noncomputable def barU (μ₀ μ : Measure E) (lam γ : E → ℝ → ℝ) (x : ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  (∫ e, (if duration lam e ≤ ENNReal.ofReal t then (1 : ℝ) else 0) *
      Real.exp (-(∫ r in (0 : ℝ)..t, γ e r * (x r).2)) ∂μ₀) +
    ∫ s in (0 : ℝ)..t,
      (∫ e, (if duration lam e ≤ ENNReal.ofReal (t - s) then (1 : ℝ) else 0) *
        Real.exp (-(∫ r in s..t, γ e (r - s) * (x r).2)) ∂μ) * (x s).1 * (x s).2

/-- **The rescaled fluctuation** `√N (X^N - X)`. -/
noncomputable def fluctuation (N : ℕ) (XN X : ℝ) : ℝ := Real.sqrt N * (XN - X)

/-- **The infection times of one individual** with marks `m i = (e_i, θ_i)` under the deterministic
force of infection `F`: `τ₀ = 0` and `τ_{i+1}` is the first time `s ≥ τ_i` at which the hazard
`∫_{τ_i}^s γ(e_i, r - τ_i) F(r) dr` reaches the threshold `θ_i` (`∞` if it never does). -/
noncomputable def limitInfectionTimes (γ : E → ℝ → ℝ) (F : ℝ → ℝ) (m : ℕ → E × ℝ) : ℕ → ℝ≥0∞
  | 0 => 0
  | i + 1 =>
    if limitInfectionTimes γ F m i = ⊤ then ⊤ else
      sInf {s : ℝ≥0∞ | s ≠ ⊤ ∧ limitInfectionTimes γ F m i ≤ s ∧
        (m i).2 ≤ ∫ r in (limitInfectionTimes γ F m i).toReal..s.toReal,
          γ (m i).1 (r - (limitInfectionTimes γ F m i).toReal) * F r}

/-- **The state of one individual** at time `t` under the deterministic force `F`: the pair
`(γ(e_i, ς), λ(e_i, ς))` with `i` the number of infections by time `t` and `ς = t - τ_i` the time
since the last infection. -/
noncomputable def limitState (lam γ : E → ℝ → ℝ) (F : ℝ → ℝ) (m : ℕ → E × ℝ) (t : ℝ) : ℝ × ℝ :=
  let i := sSup {i : ℕ | limitInfectionTimes γ F m i ≤ ENNReal.ofReal t}
  (γ (m i).1 (t - (limitInfectionTimes γ F m i).toReal),
    lam (m i).1 (t - (limitInfectionTimes γ F m i).toReal))

/-- **The law of the marks of one individual**: independent, with law `μ₀ ⊗ Exp(1)` for the initial
profile and `μ ⊗ Exp(1)` for the later ones. -/
noncomputable def individualLaw (μ₀ μ : Measure E) : Measure (ℕ → E × ℝ) :=
  Measure.infinitePi fun i => (if i = 0 then μ₀ else μ).prod (expMeasure 1)

/-- **The covariance of the state of one individual** at times `t` and `t'`, under the force `F`:
`Cov(f(state(t)), g(state(t')))` for `f, g` among the susceptibility (`Prod.fst`) and the
infectivity (`Prod.snd`). -/
noncomputable def limitCov (μ₀ μ : Measure E) (lam γ : E → ℝ → ℝ) (F : ℝ → ℝ)
    (f g : ℝ × ℝ → ℝ) (t t' : ℝ) : ℝ :=
  covariance (fun m => f (limitState lam γ F m t)) (fun m => g (limitState lam γ F m t'))
    (individualLaw μ₀ μ)

/-- **The linear Volterra system of the fluctuation limit.** For the limit `x = (S̄, F̄)`, the
noise paths `J` and `M` and paths `S`, `F`, for every `t ≥ 0`, with
`Θ(s) = S(s) F̄(s) - J(s) F̄(s) + S̄(s) F(s)`:
`S(t) = -∫₀ᵗ E[γ₀(t) γ₀(s) e^{-∫₀ᵗ γ₀ F̄}] F(s) ds
- ∫₀ᵗ ∫ₛᵗ E[γ(t - s) γ(r - s) e^{-∫ₛᵗ γ(u - s) F̄(u) du}] F(r) F̄(s) S̄(s) dr ds
+ ∫₀ᵗ E[γ(t - s) e^{-∫ₛᵗ γ(r - s) F̄(r) dr}] Θ(s) ds + J(t)` and
`F(t) = ∫₀ᵗ λ̄(t - s) Θ(s) ds + M(t)` with `λ̄ = E[λ]`. -/
def SolvesFluctuationSystem (μ₀ μ : Measure E) (lam γ : E → ℝ → ℝ) (x : ℝ → ℝ × ℝ)
    (J M S F : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0,
    S t = -(∫ s in (0 : ℝ)..t,
        (∫ e, γ e t * γ e s * Real.exp (-(∫ r in (0 : ℝ)..t, γ e r * (x r).2)) ∂μ₀) * F s) -
      (∫ s in (0 : ℝ)..t, ∫ r in s..t,
        (∫ e, γ e (t - s) * γ e (r - s) *
          Real.exp (-(∫ u in s..t, γ e (u - s) * (x u).2)) ∂μ) * F r * (x s).2 * (x s).1) +
      (∫ s in (0 : ℝ)..t,
        (∫ e, γ e (t - s) * Real.exp (-(∫ r in s..t, γ e (r - s) * (x r).2)) ∂μ) *
          (S s * (x s).2 - J s * (x s).2 + (x s).1 * F s)) + J t ∧
    F t = (∫ s in (0 : ℝ)..t, (∫ e, lam e (t - s) ∂μ) *
      (S s * (x s).2 - J s * (x s).2 + (x s).1 * F s)) + M t

/-- **The assumptions for the tightness of the fluctuations** (the source's Assumptions 2.4–2.6)
on the random profile `(λ, γ)` with law `μ` (the marks of the later infections):

* (2.4) `λ` and `γ` are sums of at most `ℓ` continuous pieces `λ^j`, `γ^j` on the intervals
  `[ξ^{j-1}, ξ^j)`, `[ζ^{j-1}, ζ^j)` between random breakpoints `0 = ξ^0 < ⋯ < ξ^ℓ = ∞`, with a
  common deterministic modulus of continuity `φ_T` of the pieces on `[0, T]`;
* (2.5) `φ_T(t) ≤ C t^α` with `α > 1/2`, and the distribution functions of the inner breakpoints
  are `ρ`-Hölder with `ρ > 1/2`;
* (2.6) the second-moment increments `E[(λ(t) - λ(s))²] ≤ (φ₁(t) - φ₁(s))^{α₁}` and
  `E[(λ(t) - λ(u))² (λ(u) - λ(s))²] ≤ (ψ₁(t) - ψ₁(s))^{β₁}` for `s < u < t`, with `α₁ > 1/2`,
  `β₁ > 1` and nondecreasing continuous `φ₁`, `ψ₁`, and the same for `γ`.

The source states them for the profiles of the later infections only. The theorems below assume
them for the initial profiles too, as the continuity of the limit of the fluctuations needs it: if a
fraction `p ∈ (0, 1)` of the individuals is initially infected with `λ₀ = 1{t < 1}`, `γ₀ = 0` and
the others have `λ₀ = 0`, `γ₀ = 1`, while the later profiles are `λ(t) = t (1 - t)₊`, `γ = 0`, then
`√N (F̄^N - F̄) = √N (p_N - p) 1{t < 1}` plus a continuous term, where `p_N` is the initial
fraction of infected individuals, and the limit jumps at `t = 1`. -/
structure FluctuationAssumptions (μ : Measure E) (lam γ : E → ℝ → ℝ) : Prop where
  /-- (2.4) and (2.5): the pieces, the breakpoints, the Hölder moduli of the pieces and the
  Hölder distribution functions of the inner breakpoints. -/
  piecewise : ∃ (ℓ : ℕ) (_ : 0 < ℓ) (ξ ζ : E → ℕ → ℝ≥0∞) (lamPiece γPiece : E → ℕ → ℝ → ℝ)
      (α ρ : ℝ), 1 / 2 < α ∧ 1 / 2 < ρ ∧
    (∀ j, Measurable fun e => ξ e j) ∧ (∀ j, Measurable fun e => ζ e j) ∧
    (∀ᵐ e ∂μ, ξ e 0 = 0 ∧ ζ e 0 = 0 ∧ ξ e ℓ = ⊤ ∧ ζ e ℓ = ⊤ ∧
      (∀ j < ℓ, ξ e j < ξ e (j + 1) ∧ ζ e j < ζ e (j + 1)) ∧
      (∀ j, Continuous (lamPiece e j) ∧ Continuous (γPiece e j)) ∧
      (∀ t ≥ 0, lam e t = ∑ j ∈ Finset.Icc 1 ℓ,
          if ξ e (j - 1) ≤ ENNReal.ofReal t ∧ ENNReal.ofReal t < ξ e j then lamPiece e j t
          else 0) ∧
      (∀ t ≥ 0, γ e t = ∑ j ∈ Finset.Icc 1 ℓ,
          if ζ e (j - 1) ≤ ENNReal.ofReal t ∧ ENNReal.ofReal t < ζ e j then γPiece e j t
          else 0)) ∧
    ∀ T > 0, ∃ C C' : ℝ,
      (∀ᵐ e ∂μ, ∀ j ∈ Finset.Icc 1 ℓ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        |lamPiece e j t - lamPiece e j s| ≤ C * |t - s| ^ α ∧
        |γPiece e j t - γPiece e j s| ≤ C * |t - s| ^ α) ∧
      ∀ j ∈ Finset.Icc 1 (ℓ - 1), ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s < t →
        (μ {e | ξ e j ≤ ENNReal.ofReal t}).toReal - (μ {e | ξ e j ≤ ENNReal.ofReal s}).toReal ≤
          C' * (t - s) ^ ρ ∧
        (μ {e | ζ e j ≤ ENNReal.ofReal t}).toReal - (μ {e | ζ e j ≤ ENNReal.ofReal s}).toReal ≤
          C' * (t - s) ^ ρ
  /-- (2.6) the Hölder-type moment bounds for the infectivity. -/
  moment_lam : ∃ (φ₁ ψ₁ : ℝ → ℝ) (α₁ β₁ : ℝ), 1 / 2 < α₁ ∧ 1 < β₁ ∧ Monotone φ₁ ∧ Continuous φ₁ ∧
    Monotone ψ₁ ∧ Continuous ψ₁ ∧ ∀ s u t : ℝ, 0 ≤ s → s < u → u < t →
      (∫ e, (lam e t - lam e s) ^ 2 ∂μ ≤ (φ₁ t - φ₁ s) ^ α₁) ∧
      ∫ e, (lam e t - lam e u) ^ 2 * (lam e u - lam e s) ^ 2 ∂μ ≤ (ψ₁ t - ψ₁ s) ^ β₁
  /-- (2.6) the Hölder-type moment bounds for the susceptibility. -/
  moment_γ : ∃ (φ₂ ψ₂ : ℝ → ℝ) (α₂ β₂ : ℝ), 1 / 2 < α₂ ∧ 1 < β₂ ∧ Monotone φ₂ ∧ Continuous φ₂ ∧
    Monotone ψ₂ ∧ Continuous ψ₂ ∧ ∀ s u t : ℝ, 0 ≤ s → s < u → u < t →
      (∫ e, (γ e t - γ e s) ^ 2 ∂μ ≤ (φ₂ t - φ₂ s) ^ α₂) ∧
      ∫ e, (γ e t - γ e u) ^ 2 * (γ e u - γ e s) ^ 2 ∂μ ≤ (ψ₂ t - ψ₂ s) ^ β₂

open Classical in
/-- **The path of a function in `D([0, T])`**: the function itself when it is càdlàg on `[0, T]`
and the zero path otherwise. -/
noncomputable def toSkorokhod (T : ℝ) (f : ℝ → ℝ) :
    MathlibExt.Probability.Martingale.SkorokhodSpace T :=
  if h : IsCadlag (fun t : Icc (0 : ℝ) T => f t) then
    MathlibExt.Probability.Martingale.SkorokhodSpace.mk _ h
  else MathlibExt.Probability.Martingale.SkorokhodSpace.mk (fun _ => 0) continuous_const.isCadlag

end Domains.Biology.Epidemiology.VaryingInfectivityFluctuations
