/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Data.Set.Card

/-!
# Reproduction number and equilibria of a malaria model with long-lasting insecticidal nets

Tchoumi, Kouakep, Fotsa Mbogne, Kamgang and Tchuenche model malaria transmission between humans
(susceptible, infectious, immune) and female mosquitoes that alternate between a questing state
and a resting state. A fraction `w` of the people owns a long-lasting insecticidal net (LLIN) and
uses it correctly; this lowers the biting rate and the vector recruitment, raises the rate of
loss of immunity and raises the death rate of questing mosquitoes. A mosquito is infected
through seven resting and six questing latent stages. This file states the source's results on
the invariance and absorbing set of the system, the global stability of the disease-free
equilibrium and the number of endemic equilibria.

The state `x : Fin 19 → ℝ` has the coordinates (`Params.field` lists the equations)

`0: S_h, 1: I_h, 2: R_h, 3: S_q, 4: E_r¹, 5: E_q¹, 6: E_r², 7: E_q², …, 14: E_r⁶, 15: E_q⁶,
16: E_r⁷, 17: I_r, 18: I_q`.

* `Params`: the parameters, including the net use `w`; `Params.Valid`: they are positive, `w`
  lies in `[0, 1]`, and the net-reduced biting rate and recruitment stay positive.
* `Params.field`: the vector field of the system (1) of the source, with `N_h = S_h + I_h + R_h`.
* `Params.reproductionNumber`: the number `ℛ₀` of the source's Eq. (4).
* `Params.region`: the set `Ω` with `0 ≤ N_h ≤ Λ_h / μ_h` and `0 ≤ N_v ≤ Λ_v(w) / μ_v`.

## Main statements

* `orthant_isInvariant`, `region_isInvariant`, `eventually_total_le`: invariance of the
  nonnegative cone and of `Ω`, and attraction of the populations to the bounds of `Ω`.
* `dfe_isGloballyAsymptoticallyStableOn`: the disease-free equilibrium is globally asymptotically
  stable on `Ω` when `ℛ₀ < ζ = μ_h / (μ_h + μ_d)`.
* `diseaseFree_isEquilibrium`, `endemic_equilibria_count`: the disease-free equilibrium, and the
  number of endemic equilibria as a function of `ℛ₀`.

## Reference

* Sylvere Yves Tchoumi, Yannick Tanekou Kouakep, Dany Joël Fotsa Mbogne, Jean Claude Kamgang and
  Jean Michel Tchuenche, *Optimal control of a malaria model with long-lasting insecticide-treated
  nets*, arXiv:2006.12536v2 (2020), Section 2, <https://doi.org/10.48550/arXiv.2006.12536>;
  published in Mathematical Modelling and Control 1 (4) (2021), 188–207,
  <https://doi.org/10.3934/mmc.2021018>.
-/

@[expose] public section

namespace WantedExt.Biology.LLINMalariaModelWanted

open Set Filter Topology
open MathlibExt.Analysis.ODE (IsForwardSolution)

/-- The parameters of the model, with the net use `w`: the human recruitment rate `Λ_h`, the
maximal vector recruitment `Λ_v^max` and its reduction `ΔΛ_v` by nets, the minimal rate
`γ_h^min` of loss of immunity and its increase `Δγ_h` by nets, the human death rate `μ_h`, the
disease-induced death rate `μ_d`, the recovery rate `δ_h`, the maximal biting rate `a_max` and its
reduction `Δ_a`, the infectivity coefficient `m` of hosts due to a bite of an infectious vector,
the infectivity `c` of infectious humans and `c̃` of immune humans, the resting-to-questing
rate `χ`, the questing-to-resting rate `β`, the vector death rate `μ_v` and the extra death
rate `Δμ_v` of questing vectors in the presence of nets. -/
structure Params where
  /-- The human recruitment rate `Λ_h`. -/
  Λh : ℝ
  /-- The maximal vector recruitment rate `Λ_v^max`. -/
  ΛvMax : ℝ
  /-- The reduction `ΔΛ_v` of the vector recruitment rate by nets. -/
  ΔΛv : ℝ
  /-- The minimal rate `γ_h^min` of loss of immunity. -/
  γMin : ℝ
  /-- The increase `Δγ_h` of the rate of loss of immunity by nets. -/
  Δγ : ℝ
  /-- The human death rate `μ_h`. -/
  μh : ℝ
  /-- The disease-induced death rate `μ_d` of infectious humans. -/
  μd : ℝ
  /-- The recovery rate `δ_h`. -/
  δh : ℝ
  /-- The maximal biting rate `a_max`. -/
  aMax : ℝ
  /-- The reduction `Δ_a` of the biting rate by nets. -/
  Δa : ℝ
  /-- The infectivity coefficient `m` of hosts due to a bite of an infectious vector. -/
  m : ℝ
  /-- The infectivity `c` of an infectious human. -/
  c : ℝ
  /-- The infectivity `c̃` of an immune human. -/
  cTilde : ℝ
  /-- The resting-to-questing rate `χ`. -/
  χ : ℝ
  /-- The questing-to-resting rate `β`. -/
  β : ℝ
  /-- The vector death rate `μ_v`. -/
  μv : ℝ
  /-- The extra death rate `Δμ_v` of questing vectors by nets. -/
  Δμv : ℝ
  /-- The proportion `w` of people who own and correctly use a net. -/
  w : ℝ

namespace Params

variable (P : Params)

/-- The parameters are admissible: `w ∈ [0, 1]`, the rates `Λ_h, μ_h, μ_d, δ_h, m, c, c̃, χ, β, μ_v`
are positive, `Δγ`, `Δμ_v` and `ΔΛ_v` are nonnegative, `γ_h^min > 0`, and the reduced
biting rate and vector recruitment stay positive: `Δ_a < a_max` and `ΔΛ_v < Λ_v^max` with
`Δ_a ≥ 0`. -/
def Valid : Prop :=
  0 ≤ P.w ∧ P.w ≤ 1 ∧ 0 < P.Λh ∧ 0 < P.ΛvMax ∧ 0 ≤ P.ΔΛv ∧ P.ΔΛv < P.ΛvMax ∧ 0 < P.γMin ∧
    0 ≤ P.Δγ ∧ 0 < P.μh ∧ 0 < P.μd ∧ 0 < P.δh ∧ 0 < P.aMax ∧ 0 ≤ P.Δa ∧ P.Δa < P.aMax ∧
    0 < P.m ∧ 0 < P.c ∧ 0 < P.cTilde ∧ 0 < P.χ ∧ 0 < P.β ∧ 0 < P.μv ∧ 0 ≤ P.Δμv

/-- The biting rate `a(w) = a_max - w Δ_a`. -/
def biting : ℝ := P.aMax - P.w * P.Δa

/-- The vector recruitment rate `Λ_v(w) = Λ_v^max - w ΔΛ_v`. -/
def recruitment : ℝ := P.ΛvMax - P.w * P.ΔΛv

/-- The rate `γ_h(w) = γ_h^min + w Δγ_h` of loss of immunity. -/
def immunityLoss : ℝ := P.γMin + P.w * P.Δγ

/-- The death rate `μ_v + w Δμ_v` of questing vectors. -/
def questingDeath : ℝ := P.μv + P.w * P.Δμv

/-- **The system (1)** for `x = (S_h, I_h, R_h, S_q, E_r¹, E_q¹, …, E_r⁶, E_q⁶, E_r⁷, I_r, I_q)`:
with `N_h = S_h + I_h + R_h`, `a = a(w)`, `α_h = a m I_q / N_h`, `α_v = a (c I_h + c̃ R_h) / N_h`,

`S_h' = Λ_h + γ_h R_h - (α_h + μ_h) S_h`, `I_h' = α_h S_h - (δ_h + μ_h + μ_d) I_h`,
`R_h' = δ_h I_h - (γ_h + μ_h) R_h`, `S_q' = Λ_v(w) - (α_v + μ_v + w Δμ_v) S_q`,
`(E_r¹)' = α_v S_q - (χ + μ_v) E_r¹`,
`(E_q^i)' = χ E_r^i - (β + μ_v + w Δμ_v) E_q^i` for `1 ≤ i ≤ 6`,
`(E_r^i)' = β E_q^{i-1} - (χ + μ_v) E_r^i` for `2 ≤ i ≤ 7`,
`I_r' = β I_q - (χ + μ_v) I_r`, `I_q' = χ (E_r⁷ + I_r) - (β + μ_v + w Δμ_v) I_q`. -/
noncomputable def field (x : Fin 19 → ℝ) : Fin 19 → ℝ :=
  let Nh := x 0 + x 1 + x 2
  let αh := P.biting * P.m * x 18 / Nh
  let αv := P.biting * (P.c * x 1 + P.cTilde * x 2) / Nh
  ![P.Λh + P.immunityLoss * x 2 - (αh + P.μh) * x 0,
    αh * x 0 - (P.δh + P.μh + P.μd) * x 1,
    P.δh * x 1 - (P.immunityLoss + P.μh) * x 2,
    P.recruitment - (αv + P.questingDeath) * x 3,
    αv * x 3 - (P.χ + P.μv) * x 4,
    P.χ * x 4 - (P.β + P.questingDeath) * x 5,
    P.β * x 5 - (P.χ + P.μv) * x 6,
    P.χ * x 6 - (P.β + P.questingDeath) * x 7,
    P.β * x 7 - (P.χ + P.μv) * x 8,
    P.χ * x 8 - (P.β + P.questingDeath) * x 9,
    P.β * x 9 - (P.χ + P.μv) * x 10,
    P.χ * x 10 - (P.β + P.questingDeath) * x 11,
    P.β * x 11 - (P.χ + P.μv) * x 12,
    P.χ * x 12 - (P.β + P.questingDeath) * x 13,
    P.β * x 13 - (P.χ + P.μv) * x 14,
    P.χ * x 14 - (P.β + P.questingDeath) * x 15,
    P.β * x 15 - (P.χ + P.μv) * x 16,
    P.β * x 18 - (P.χ + P.μv) * x 17,
    P.χ * (x 16 + x 17) - (P.β + P.questingDeath) * x 18]

/-- The total human population `N_h = S_h + I_h + R_h`. -/
def humans (x : Fin 19 → ℝ) : ℝ := x 0 + x 1 + x 2

/-- The total vector population `N_v`: the sum of the vector coordinates `S_q`, `E_r¹, …, E_r⁷`,
`E_q¹, …, E_q⁶`, `I_r` and `I_q`. -/
def vectors (x : Fin 19 → ℝ) : ℝ := ∑ i ∈ Finset.Icc (3 : Fin 19) 18, x i

/-- The set `Ω`: all coordinates are nonnegative, `N_h ≤ Λ_h / μ_h` and `N_v ≤ Λ_v(w) / μ_v`. -/
def region : Set (Fin 19 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ humans x ≤ P.Λh / P.μh ∧ vectors x ≤ P.recruitment / P.μv}

/-- The disease-free equilibrium: `S_h = N_h^* = Λ_h / μ_h`, `S_q = Λ_v(w) / (μ_v + w Δμ_v)` and
all infected and latent compartments zero. -/
noncomputable def diseaseFree : Fin 19 → ℝ :=
  fun i => if i = 0 then P.Λh / P.μh else if i = 3 then P.recruitment / P.questingDeath else 0

/-- The resting frequency `f_r = χ / (χ + μ_v)`. -/
noncomputable def restingFrequency : ℝ := P.χ / (P.χ + P.μv)

/-- The questing frequency `f_q = β / (β + μ_v + w Δμ_v)`. -/
noncomputable def questingFrequency : ℝ := P.β / (P.β + P.questingDeath)

/-- The basic reproduction number
`ℛ₀ = S_v^* a m (f_r f_q)⁷ / (β (1 - f_q f_r)) · a [c (γ_h + μ_h) + c̃ δ_h] /
(N_h^* (δ_h + μ_h + μ_d) (γ_h + μ_h))`, with `a = a(w)`, `γ_h = γ_h(w)`,
`S_v^* = Λ_v(w) / (μ_v + w Δμ_v)` and `N_h^* = Λ_h / μ_h`. -/
noncomputable def reproductionNumber : ℝ :=
  (P.recruitment / P.questingDeath) * P.biting * P.m *
      (P.restingFrequency * P.questingFrequency) ^ 7 /
      (P.β * (1 - P.questingFrequency * P.restingFrequency)) *
    (P.biting * (P.c * (P.immunityLoss + P.μh) + P.cTilde * P.δh) /
      ((P.Λh / P.μh) * (P.δh + P.μh + P.μd) * (P.immunityLoss + P.μh)))

/-- The exit rate `D = δ_h + μ_h + μ_d` of the infectious humans. -/
def infectiousExit : ℝ := P.δh + P.μh + P.μd

/-- The ratio `C = δ_h / (γ_h(w) + μ_h)` of immune to infectious humans at an endemic
equilibrium. -/
noncomputable def immuneRatio : ℝ := P.δh / (P.immunityLoss + P.μh)

/-- The vector infection coefficient `A = a(w) (c + c̃ C)`. -/
noncomputable def infection : ℝ := P.biting * (P.c + P.cTilde * P.immuneRatio)

/-- The coefficient `b₂ = Λ_h (1 + C) (A + (μ_v + w Δμ_v)(1 + C))`. -/
noncomputable def endemicB2 : ℝ :=
  P.Λh * (1 + P.immuneRatio) * (P.infection + P.questingDeath * (1 + P.immuneRatio))

/-- The coefficient `b₁ = Λ_h D (μ_v + w Δμ_v)(D - γ_h(w) C) / μ_h`. -/
noncomputable def endemicB1 : ℝ :=
  P.Λh * P.infectiousExit * P.questingDeath *
    (P.infectiousExit - P.immunityLoss * P.immuneRatio) / P.μh

/-- The coefficient `b₀ = Λ_h D² (μ_v + w Δμ_v)`. -/
noncomputable def endemicB0 : ℝ := P.Λh * P.infectiousExit ^ 2 * P.questingDeath

/-- The number `ℛ_c = μ_h (A + 2 (μ_v + w Δμ_v)(1 + C)) / ((μ_v + w Δμ_v)(D - γ_h(w) C))`. -/
noncomputable def criticalR : ℝ :=
  P.μh * (P.infection + 2 * P.questingDeath * (1 + P.immuneRatio)) /
    (P.questingDeath * (P.infectiousExit - P.immunityLoss * P.immuneRatio))

/-- The number `ℛ₋ = ℛ_c - 2 b₀ b₂ / b₁² - 2 √(b₀ b₂ (b₀ b₂ + b₁² (1 - ℛ_c))) / b₁²`. -/
noncomputable def criticalRMinus : ℝ :=
  P.criticalR - 2 * P.endemicB0 * P.endemicB2 / P.endemicB1 ^ 2 -
    2 * Real.sqrt (P.endemicB0 * P.endemicB2 *
      (P.endemicB0 * P.endemicB2 + P.endemicB1 ^ 2 * (1 - P.criticalR))) / P.endemicB1 ^ 2

/-- The number `ℛ₊ = ℛ_c - 2 b₀ b₂ / b₁² + 2 √(b₀ b₂ (b₀ b₂ + b₁² (1 - ℛ_c))) / b₁²`. -/
noncomputable def criticalRPlus : ℝ :=
  P.criticalR - 2 * P.endemicB0 * P.endemicB2 / P.endemicB1 ^ 2 +
    2 * Real.sqrt (P.endemicB0 * P.endemicB2 *
      (P.endemicB0 * P.endemicB2 + P.endemicB1 ^ 2 * (1 - P.criticalR))) / P.endemicB1 ^ 2

/-- An endemic equilibrium: an equilibrium of the system with all 19 coordinates positive. -/
def IsEndemic (x : Fin 19 → ℝ) : Prop := (∀ i, 0 < x i) ∧ P.field x = 0

end Params

/-- **Global asymptotic stability on a set** `A`: `xs` is Lyapunov stable relative to the forward
solutions that start in `A` (for every `ε > 0` there is `r > 0` such that such a solution with
`‖x 0 - xs‖ < r` stays within `ε` of `xs`), and every forward solution that starts in `A`
converges to `xs`. -/
def IsGloballyAsymptoticallyStableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (A : Set E) (xs : E) : Prop :=
  (∀ ε > 0, ∃ r > 0, ∀ x : ℝ → E, IsForwardSolution f x → x 0 ∈ A → ‖x 0 - xs‖ < r →
    ∀ t, 0 ≤ t → ‖x t - xs‖ < ε) ∧
  ∀ x : ℝ → E, IsForwardSolution f x → x 0 ∈ A → Tendsto x atTop (𝓝 xs)

/-- **Invariance of the nonnegative cone.** For admissible parameters, every forward solution of
the system that starts in the nonnegative cone `ℝ¹⁹₊` stays in it.

Source: Tchoumi et al., arXiv:2006.12536v2, Proposition 2.1. -/
theorem_wanted orthant_isInvariant (P : Params) (hP : P.Valid) :
    ∀ x : ℝ → Fin 19 → ℝ, IsForwardSolution P.field x → (∀ i, 0 ≤ x 0 i) →
      ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i

/-- **Invariance of `Ω`.** For admissible parameters, every forward solution of the system that
starts in `Ω` stays in it. The set `Ω` is compact.

Source: Tchoumi et al., arXiv:2006.12536v2, Proposition 2.2. -/
theorem_wanted region_isInvariant (P : Params) (hP : P.Valid) :
    IsCompact P.region ∧
      ∀ x : ℝ → Fin 19 → ℝ, IsForwardSolution P.field x → x 0 ∈ P.region →
        ∀ t, 0 ≤ t → x t ∈ P.region

/-- **Attraction to `Ω`.** For admissible parameters, along every forward solution of the system
that starts in the nonnegative cone, for every `ε > 0` the human population is eventually at most
`Λ_h / μ_h + ε` and the vector population is eventually at most `Λ_v(w) / μ_v + ε`.

Source: Tchoumi et al., arXiv:2006.12536v2, Proposition 2.2. -/
theorem_wanted eventually_total_le (P : Params) (hP : P.Valid) :
    ∀ x : ℝ → Fin 19 → ℝ, IsForwardSolution P.field x → (∀ i, 0 ≤ x 0 i) →
      ∀ ε > 0, ∀ᶠ t in atTop,
        Params.humans (x t) ≤ P.Λh / P.μh + ε ∧
          Params.vectors (x t) ≤ P.recruitment / P.μv + ε

/-- **Global stability of the disease-free equilibrium.** For admissible parameters with
`ℛ₀ < ζ = μ_h / (μ_h + μ_d)`, the disease-free equilibrium is globally asymptotically stable on
`Ω`.

Source: Tchoumi et al., arXiv:2006.12536v2, Theorem 2.3. -/
theorem_wanted dfe_isGloballyAsymptoticallyStableOn (P : Params) (hP : P.Valid)
    (h : P.reproductionNumber < P.μh / (P.μh + P.μd)) :
    IsGloballyAsymptoticallyStableOn P.field P.region P.diseaseFree

/-- **The disease-free equilibrium.** For admissible parameters, `Params.diseaseFree` is an
equilibrium of the system.

Source: Tchoumi et al., arXiv:2006.12536v2, Theorem 2.1. -/
theorem_wanted diseaseFree_isEquilibrium (P : Params) (hP : P.Valid) :
    P.field P.diseaseFree = 0

/-- **Endemic equilibria.** For admissible parameters, an endemic equilibrium (an equilibrium
with all coordinates positive) corresponds to a positive root `α_h` of the quadratic
`-b₂ α² + b₁ (ℛ₀ - ℛ_c) α + b₀ (ℛ₀ - 1) = 0`, whose discriminant
`b₁² (ℛ₀ - ℛ_c)² + 4 b₀ b₂ (ℛ₀ - 1)` vanishes at `ℛ₋` and `ℛ₊`, with `ℛ₋ < ℛ_c < ℛ₊` when
`ℛ_c < 1`. The system has exactly one endemic equilibrium if `ℛ₀ > 1`, and if `ℛ₀ = 1` and
`ℛ_c < 1`; exactly two if `ℛ_c < ℛ₀ < min {1, ℛ₋}` or `max {ℛ_c, ℛ₊} < ℛ₀ < 1`; exactly one if
`ℛ₀ ∈ {ℛ₋, ℛ₊}` and `ℛ_c < ℛ₀ < 1`; and none otherwise. The source's Theorem 2.4 lists the first
three cases and says that there is no endemic equilibrium elsewhere, which leaves out the case
`ℛ₀ = ℛ₊ < 1`, with a double root. The source's Eq. (15) prints the number `ℛ_c` with
`A + μ (1 + C)` where the quadratic computed from system (1) has `A + 2 μ (1 + C)`, with
`μ = μ_v + w Δμ_v`; this statement uses the latter.

Source: Tchoumi et al., arXiv:2006.12536v2, Theorem 2.4 and its proof, Eqs. (14)–(15). -/
theorem_wanted endemic_equilibria_count (P : Params) (hP : P.Valid) :
    (1 < P.reproductionNumber → {x | P.IsEndemic x}.encard = 1) ∧
    (P.reproductionNumber = 1 → P.criticalR < 1 → {x | P.IsEndemic x}.encard = 1) ∧
    ((P.criticalR < P.reproductionNumber ∧
        P.reproductionNumber < min 1 P.criticalRMinus) ∨
      (max P.criticalR P.criticalRPlus < P.reproductionNumber ∧ P.reproductionNumber < 1) →
        {x | P.IsEndemic x}.encard = 2) ∧
    ((P.reproductionNumber = P.criticalRMinus ∨ P.reproductionNumber = P.criticalRPlus) →
      P.criticalR < P.reproductionNumber → P.reproductionNumber < 1 →
        {x | P.IsEndemic x}.encard = 1) ∧
    (¬ (1 < P.reproductionNumber) →
      ¬ (P.reproductionNumber = 1 ∧ P.criticalR < 1) →
      ¬ ((P.criticalR < P.reproductionNumber ∧ P.reproductionNumber < min 1 P.criticalRMinus) ∨
        (max P.criticalR P.criticalRPlus < P.reproductionNumber ∧ P.reproductionNumber < 1)) →
      ¬ ((P.reproductionNumber = P.criticalRMinus ∨ P.reproductionNumber = P.criticalRPlus) ∧
        P.criticalR < P.reproductionNumber ∧ P.reproductionNumber < 1) →
      {x | P.IsEndemic x}.encard = 0)

end WantedExt.Biology.LLINMalariaModelWanted
