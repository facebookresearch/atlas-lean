/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Monotone.Basic

/-!
# Reinfection thresholds for backward bifurcation in a recurrent tuberculosis model

Wangari and Stone's model of tuberculosis with exogenous reinfection of latently infected
individuals and recurrent TB from reinfection of recovered individuals: susceptible `S`, latently
infected `E`, infectious `I` and recovered `R` individuals, with total population
`N = S + E + I + R` and force of infection `λ = c β I / N`,

* `S' = Λ - λ S - μ S`,
* `E' = (1 - q) λ S + (1 - σ) θ λ R - p λ E - (k + μ) E`,
* `I' = q λ S + σ θ λ R + p λ E + k E - (μ + r + μ_d) I`,
* `R' = r I - θ λ R - μ R`.

* `field`, `diseaseFree`, `reproductionNumber` and `IsEndemicEquilibrium` give the model, its
  disease-free equilibrium, its basic reproduction number and its endemic equilibria.
* `HasBackwardBifurcation` and `HasForwardBifurcation` give the direction of the branch of
  endemic equilibria that leaves the disease-free equilibrium at `R₀ = 1`, the transmission
  probability `β` being the bifurcation parameter.
* `recurrentTuberculosis_thresholds` states the stability of the disease-free equilibrium
  (Theorem 1), the equilibrium cubic (Eqs. (4)–(5)), the threshold `θ_c` for recurrent TB alone
  (Theorem 2, Eq. (19)), the exogenous-reinfection threshold `p_c` (Lemma 3) and the hysteresis
  to the left of `R₀ = 1` (Fig. 9).

Source: I. M. Wangari and L. Stone, "Backward bifurcation and hysteresis in models of recurrent
tuberculosis", PLoS ONE 13(3) (2018), e0194256, doi:10.1371/journal.pone.0194256 (PMC5863985):
Eqs. (1)–(8) and (18)–(21), Theorems 1 and 2, Lemmas 2 and 3, Table 2 and Fig. 9.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.RecurrentTuberculosisWanted

open MathlibExt.Analysis.ODE Filter Topology

/-- **Parameters of the recurrent tuberculosis model** (Wangari and Stone 2018, Eq. (1) and
Table 1): recruitment `Λ`, natural mortality `μ`, TB mortality `μd`, recovery rate `r`,
reactivation rate `k`, contact rate `c`, transmission probability per contact `β`, fraction `q`
of new infections progressing fast, probability `σ` of fast progression after reinfection of a
recovered individual, relative susceptibility `θ` of recovered individuals to reinfection, and
relative susceptibility `p` of latently infected individuals to exogenous reinfection. -/
structure Params where
  /-- Recruitment rate. -/
  Λ : ℝ
  /-- Natural mortality rate. -/
  μ : ℝ
  /-- TB mortality rate. -/
  μd : ℝ
  /-- Recovery (treatment) rate. -/
  r : ℝ
  /-- Endogenous reactivation rate. -/
  k : ℝ
  /-- Contact rate. -/
  c : ℝ
  /-- Transmission probability per contact. -/
  β : ℝ
  /-- Fraction of new infections progressing fast. -/
  q : ℝ
  /-- Probability of fast progression after reinfection of a recovered individual. -/
  σ : ℝ
  /-- Relative susceptibility of recovered individuals to reinfection. -/
  θ : ℝ
  /-- Relative susceptibility of latently infected individuals to exogenous reinfection. -/
  p : ℝ

namespace Params

/-- **Admissible parameters**: `Λ, μ, μd, r, k, c, β > 0`, `q, σ ∈ [0, 1]` and `θ, p ≥ 0`. -/
def Valid (P : Params) : Prop :=
  0 < P.Λ ∧ 0 < P.μ ∧ 0 < P.μd ∧ 0 < P.r ∧ 0 < P.k ∧ 0 < P.c ∧ 0 < P.β ∧
    0 ≤ P.q ∧ P.q ≤ 1 ∧ 0 ≤ P.σ ∧ P.σ ≤ 1 ∧ 0 ≤ P.θ ∧ 0 ≤ P.p

end Params

/-- **Total population** `N = S + E + I + R` of a state `x = (S, E, I, R)`, the entries indexed
by `0, 1, 2, 3`. -/
def totalPopulation (x : Fin 4 → ℝ) : ℝ := x 0 + x 1 + x 2 + x 3

/-- **Force of infection** `λ = c β I / N` at a state `x = (S, E, I, R)`, with the convention
`λ = 0` when `N = 0`. -/
noncomputable def forceOfInfection (P : Params) (x : Fin 4 → ℝ) : ℝ :=
  P.c * P.β * x 2 / totalPopulation x

/-- **The recurrent tuberculosis vector field** (Wangari and Stone 2018, Eq. (1)): at
`x = (S, E, I, R)` with force of infection `λ`, the right-hand sides
`Λ - λ S - μ S`, `(1 - q) λ S + (1 - σ) θ λ R - p λ E - (k + μ) E`,
`q λ S + σ θ λ R + p λ E + k E - (μ + r + μd) I` and `r I - θ λ R - μ R`. -/
noncomputable def field (P : Params) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let l := forceOfInfection P x
  ![P.Λ - l * x 0 - P.μ * x 0,
    (1 - P.q) * l * x 0 + (1 - P.σ) * P.θ * l * x 3 - P.p * l * x 1 - (P.k + P.μ) * x 1,
    P.q * l * x 0 + P.σ * P.θ * l * x 3 + P.p * l * x 1 + P.k * x 1 -
      (P.μ + P.r + P.μd) * x 2,
    P.r * x 2 - P.θ * l * x 3 - P.μ * x 3]

/-- **The disease-free equilibrium** `(Λ / μ, 0, 0, 0)`. -/
noncomputable def diseaseFree (P : Params) : Fin 4 → ℝ := ![P.Λ / P.μ, 0, 0, 0]

/-- **Basic reproduction number** (Wangari and Stone 2018, Eq. (3)):
`R₀ = c β (k + μ q) / ((μ + k) (μ + r + μd))`. It does not involve `p`, `θ` or `σ`. -/
noncomputable def reproductionNumber (P : Params) : ℝ :=
  P.c * P.β * (P.k + P.μ * P.q) / ((P.μ + P.k) * (P.μ + P.r + P.μd))

/-- **Endemic equilibrium**: a state `x = (S, E, I, R)` with `S, E, R ≥ 0` and `I > 0` at which
the vector field vanishes. -/
def IsEndemicEquilibrium (P : Params) (x : Fin 4 → ℝ) : Prop :=
  0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 < x 2 ∧ 0 ≤ x 3 ∧ field P x = 0

/-- **Local asymptotic stability of a point** for `x' = f(x)`: it is Lyapunov stable
(`MathlibExt.Analysis.ODE.IsLyapunovStable`), and there is `r > 0` such that every forward
solution starting within distance `r` of it converges to it. -/
def IsLocallyAsymptoticallyStable (f : (Fin 4 → ℝ) → Fin 4 → ℝ) (xs : Fin 4 → ℝ) : Prop :=
  IsLyapunovStable f xs ∧
    ∃ r > 0, ∀ x : ℝ → Fin 4 → ℝ, IsForwardSolution f x → ‖x 0 - xs‖ < r →
      Tendsto x atTop (𝓝 xs)

/-- The parameters `P` with transmission probability `b` in place of `P.β`. -/
def withBeta (P : Params) (b : ℝ) : Params := { P with β := b }

/-- **Backward bifurcation at `R₀ = 1`**, with `β` as the bifurcation parameter and the other
parameters of `P` fixed: arbitrarily close to `R₀ = 1` and to the disease-free equilibrium there
are endemic equilibria with `R₀ < 1`, and every endemic equilibrium close enough to the
disease-free equilibrium, at a transmission probability with `R₀` close enough to `1`, has
`R₀ < 1`. Distances are in the sup norm. -/
def HasBackwardBifurcation (P : Params) : Prop :=
  (∀ η > 0, ∃ b : ℝ, |reproductionNumber (withBeta P b) - 1| < η ∧
      reproductionNumber (withBeta P b) < 1 ∧
      ∃ x, IsEndemicEquilibrium (withBeta P b) x ∧ ‖x - diseaseFree P‖ < η) ∧
    ∃ δ > 0, ∀ (b : ℝ) (x : Fin 4 → ℝ), |reproductionNumber (withBeta P b) - 1| < δ →
      IsEndemicEquilibrium (withBeta P b) x → ‖x - diseaseFree P‖ < δ →
        reproductionNumber (withBeta P b) < 1

/-- **Forward bifurcation at `R₀ = 1`**, with `β` as the bifurcation parameter and the other
parameters of `P` fixed: as `HasBackwardBifurcation` with `R₀ > 1` in place of `R₀ < 1`. -/
def HasForwardBifurcation (P : Params) : Prop :=
  (∀ η > 0, ∃ b : ℝ, |reproductionNumber (withBeta P b) - 1| < η ∧
      1 < reproductionNumber (withBeta P b) ∧
      ∃ x, IsEndemicEquilibrium (withBeta P b) x ∧ ‖x - diseaseFree P‖ < η) ∧
    ∃ δ > 0, ∀ (b : ℝ) (x : Fin 4 → ℝ), |reproductionNumber (withBeta P b) - 1| < δ →
      IsEndemicEquilibrium (withBeta P b) x → ‖x - diseaseFree P‖ < δ →
        1 < reproductionNumber (withBeta P b)

/-- **Cubic coefficient `a₃ = θ p`** of the equilibrium polynomial (Wangari and Stone 2018,
Eq. (5)). -/
def cubicA3 (P : Params) : ℝ := P.θ * P.p

/-- **Coefficient `a₂`** of the equilibrium polynomial (Wangari and Stone 2018, Eqs. (5)–(6),
`a₂ = c θ p (β₀ - β)` with `β₀` multiplied out): `θ p (μ + μd) + (1 - q) (μ + μd) θ +
(1 - σ) θ r + θ (k + μ q) + p (μ + r) - c θ p β`. -/
def cubicA2 (P : Params) : ℝ :=
  P.θ * P.p * (P.μ + P.μd) + (1 - P.q) * (P.μ + P.μd) * P.θ + (1 - P.σ) * P.θ * P.r +
    P.θ * (P.k + P.μ * P.q) + P.p * (P.μ + P.r) - P.c * P.θ * P.p * P.β

/-- **Coefficient `a₁`** of the equilibrium polynomial (Wangari and Stone 2018, Eqs. (5) and
(7), `a₁ = c (q θ μ + θ k + μ p) (β₁ - β)` with `β₁` multiplied out):
`θ (μ + μd) (μ + k) + μ p (μ + r + μd) + r θ μ (1 - σ) + (1 - q) (μ + μd) μ + r (μ + k) +
μ (k + μ q) - c (q θ μ + θ k + μ p) β`. -/
def cubicA1 (P : Params) : ℝ :=
  P.θ * (P.μ + P.μd) * (P.μ + P.k) + P.μ * P.p * (P.μ + P.r + P.μd) +
    P.r * P.θ * P.μ * (1 - P.σ) + (1 - P.q) * (P.μ + P.μd) * P.μ + P.r * (P.μ + P.k) +
    P.μ * (P.k + P.μ * P.q) - P.c * (P.q * P.θ * P.μ + P.θ * P.k + P.μ * P.p) * P.β

/-- **Coefficient `a₀`** of the equilibrium polynomial (Wangari and Stone 2018, Eqs. (5) and
(8), `a₀ = c μ (k + μ q) (β_R - β)`): `μ (μ + r + μd) (μ + k) - c μ (k + μ q) β`. -/
def cubicA0 (P : Params) : ℝ :=
  P.μ * (P.μ + P.r + P.μd) * (P.μ + P.k) - P.c * P.μ * (P.k + P.μ * P.q) * P.β

/-- **Quadratic coefficient `b₂`** for recurrent TB alone (Wangari and Stone 2018, Eq. (19)):
`(1 - q) (μ + μd) θ + (1 - σ) θ r + θ (k + μ q)`. -/
def quadB2 (P : Params) : ℝ :=
  (1 - P.q) * (P.μ + P.μd) * P.θ + (1 - P.σ) * P.θ * P.r + P.θ * (P.k + P.μ * P.q)

/-- **Coefficient `b₁`** for recurrent TB alone (Wangari and Stone 2018, Eq. (19)):
`θ (μ + μd) (μ + k) + r θ μ (1 - σ) + (1 - q) (μ + μd) μ + r (μ + k) + μ (k + μ q) -
c β (q θ μ + θ k)`. -/
def quadB1 (P : Params) : ℝ :=
  P.θ * (P.μ + P.μd) * (P.μ + P.k) + P.r * P.θ * P.μ * (1 - P.σ) +
    (1 - P.q) * (P.μ + P.μd) * P.μ + P.r * (P.μ + P.k) + P.μ * (P.k + P.μ * P.q) -
    P.c * P.β * (P.q * P.θ * P.μ + P.θ * P.k)

/-- **Coefficient `b₀`** for recurrent TB alone (Wangari and Stone 2018, Eq. (19)):
`μ (μ + r + μd) (μ + k) (1 - R₀)`. -/
noncomputable def quadB0 (P : Params) : ℝ :=
  P.μ * (P.μ + P.r + P.μd) * (P.μ + P.k) * (1 - reproductionNumber P)

/-- **Critical recurrent-TB reinfection level** `θ_c = ((μ + r) (μ + k) + μ μd (1 - q)) /
(r (k + μ σ))`. -/
noncomputable def criticalTheta (P : Params) : ℝ :=
  ((P.μ + P.r) * (P.μ + P.k) + P.μ * P.μd * (1 - P.q)) / (P.r * (P.k + P.μ * P.σ))

/-- **Reinfection thresholds for backward bifurcation in a recurrent tuberculosis model**
(Wangari and Stone 2018, Theorems 1 and 2, Eqs. (4)–(5) and (19), Lemma 3, Fig. 9).

1. *Disease-free equilibrium.* For admissible parameters, the disease-free equilibrium
   `(Λ / μ, 0, 0, 0)` is locally asymptotically stable if `R₀ < 1` and unstable (not Lyapunov
   stable) if `R₀ > 1`.
2. *Equilibrium cubic.* For admissible parameters, the force of infection `λ = c β I / N` maps
   the endemic equilibria bijectively onto the positive roots of
   `a₃ λ³ + a₂ λ² + a₁ λ + a₀ = 0`: every endemic equilibrium has a positive force of infection
   that is a root, and every positive root is the force of infection of exactly one endemic
   equilibrium.
3. *Recurrent TB alone* (`p = 0`). For admissible parameters with `p = 0`, the force of
   infection maps the endemic equilibria bijectively onto the positive roots of
   `b₂ λ² + b₁ λ + b₀ = 0`, where `b₂ > 0` when `θ > 0` and `b₀ = μ (μ + r + μd) (μ + k)
   (1 - R₀)`. With `θ_c = ((μ + r) (μ + k) + μ μd (1 - q)) / (r (k + μ σ))`, the bifurcation at
   `R₀ = 1` is backward if `θ > θ_c` and forward if `θ < θ_c`. If `θ > θ_c`, there is `R_c`
   with `0 < R_c < 1` at which the discriminant `b₁² - 4 b₂ b₀` vanishes (for the transmission
   probability with `R₀ = R_c`), and for every transmission probability with `R_c < R₀ < 1` there
   are exactly two endemic equilibria.
4. *Exogenous reinfection of latents.* For admissible parameters with `q < 1`, there is a
   critical level `p_c(θ)`, strictly decreasing in `θ ≥ 0`, such that for `θ ≥ 0` and `p ≥ 0`
   the bifurcation at `R₀ = 1` is backward if `p > p_c(θ)` and forward if `p < p_c(θ)`.
5. *Hysteresis.* There are admissible parameters with `p > 0` and `θ > 0` for which the
   bifurcation at `R₀ = 1` is forward and yet, for some transmission probability with `R₀ < 1`,
   there are two distinct endemic equilibria.

The source prints `θ_c` (Eq. (21)) with `(1 - σ) (μ + μd) μ` in place of `(1 - q) (μ + μd) μ`
in the numerator; the value above is what its `b₁` (Eq. (19)) gives at `R₀ = 1`, and the two
agree when `q = σ`. Its `p_c` (Eq. (13)) divides by `1 - q`; for `q = 1` the coefficient `a₁` at
`R₀ = 1` does not depend on `p`, so no threshold in `p` separates the two directions. The
coefficients `a₂` and `a₁` are the source's `c θ p (β₀ - β)` and `c (q θ μ + θ k + μ p) (β₁ - β)`
multiplied out, which agree with them whenever the source's `β₀` and `β₁` are defined.

Source: I. M. Wangari and L. Stone, "Backward bifurcation and hysteresis in models of recurrent
tuberculosis", PLoS ONE 13(3) (2018), e0194256, doi:10.1371/journal.pone.0194256: Eqs. (1)–(8),
Theorem 1, Lemmas 2 and 3 with Eqs. (13)–(14), Table 2, Fig. 9, and Eqs. (18)–(21) with
Theorem 2. -/
theorem_wanted recurrentTuberculosis_thresholds :
    (∀ P : Params, P.Valid →
      (reproductionNumber P < 1 → IsLocallyAsymptoticallyStable (field P) (diseaseFree P)) ∧
      (1 < reproductionNumber P → ¬ IsLyapunovStable (field P) (diseaseFree P))) ∧
    (∀ P : Params, P.Valid →
      (∀ x, IsEndemicEquilibrium P x → 0 < forceOfInfection P x ∧
        cubicA3 P * forceOfInfection P x ^ 3 + cubicA2 P * forceOfInfection P x ^ 2 +
          cubicA1 P * forceOfInfection P x + cubicA0 P = 0) ∧
      ∀ l : ℝ, 0 < l → cubicA3 P * l ^ 3 + cubicA2 P * l ^ 2 + cubicA1 P * l + cubicA0 P = 0 →
        ∃! x, IsEndemicEquilibrium P x ∧ forceOfInfection P x = l) ∧
    (∀ P : Params, P.Valid → P.p = 0 →
      ((∀ x, IsEndemicEquilibrium P x → 0 < forceOfInfection P x ∧
        quadB2 P * forceOfInfection P x ^ 2 + quadB1 P * forceOfInfection P x +
          quadB0 P = 0) ∧
        (∀ l : ℝ, 0 < l → quadB2 P * l ^ 2 + quadB1 P * l + quadB0 P = 0 →
          ∃! x, IsEndemicEquilibrium P x ∧ forceOfInfection P x = l) ∧
        (0 < P.θ → 0 < quadB2 P)) ∧
      (criticalTheta P < P.θ → HasBackwardBifurcation P) ∧
      (P.θ < criticalTheta P → HasForwardBifurcation P) ∧
      (criticalTheta P < P.θ → ∃ Rc : ℝ, 0 < Rc ∧ Rc < 1 ∧
        (∀ b : ℝ, reproductionNumber (withBeta P b) = Rc →
          discrim (quadB2 (withBeta P b)) (quadB1 (withBeta P b)) (quadB0 (withBeta P b)) = 0) ∧
        ∀ b : ℝ, Rc < reproductionNumber (withBeta P b) → reproductionNumber (withBeta P b) < 1 →
          {x | IsEndemicEquilibrium (withBeta P b) x}.encard = 2)) ∧
    (∀ P : Params, P.Valid → P.q < 1 →
      ∃ pc : ℝ → ℝ, StrictAntiOn pc (Set.Ici 0) ∧
        ∀ θ p : ℝ, 0 ≤ θ → 0 ≤ p →
          (pc θ < p → HasBackwardBifurcation { P with θ := θ, p := p }) ∧
          (p < pc θ → HasForwardBifurcation { P with θ := θ, p := p })) ∧
    ∃ P : Params, P.Valid ∧ 0 < P.p ∧ 0 < P.θ ∧ HasForwardBifurcation P ∧
      ∃ b : ℝ, reproductionNumber (withBeta P b) < 1 ∧
        ∃ x y, x ≠ y ∧ IsEndemicEquilibrium (withBeta P b) x ∧
          IsEndemicEquilibrium (withBeta P b) y

end WantedExt.Biology.Epidemiology.RecurrentTuberculosisWanted
