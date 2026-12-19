/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Viral-load-weighted SEI threshold dynamics

Chhetri and Dasu reduce a within-host model of COVID-19 to one number, the area under the viral
load curve `N_h = α (∫_{d₁}^{d₂} U*(s) ds) / (y + μ_v)`, which scales transmission and
disease-induced death in a between-host SEI model. This module defines that model, its basic
reproduction number and equilibria, and states its threshold dynamics: positivity, the attracting
invariant region, global stability of the infection-free equilibrium below the threshold, the
unique endemic equilibrium above it, the forward transcritical bifurcation, and the dependence of
`R₀` on the within-host model through `N_h` only.

## Main statements

* `viralLoadWeightedSEI_threshold_dynamics`.

## References

* B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale model
  for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024), 20240006,
  https://doi.org/10.1515/cmb-2024-0006; arXiv:2108.12150v1, Sections 2.1–2.4.
-/

@[expose] public section

namespace WantedExt.Biology.ViralLoadWeightedSEIThresholdsWanted

open Filter MeasureTheory Set Topology intervalIntegral

noncomputable section

/-- The between-host compartments `(S, E, I)`: susceptible, exposed and infectious hosts.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.1, eqs. (2.18)–(2.20). -/
abbrev State := Fin 3 → ℝ

/-- Parameters of the nested viral-load-weighted SEI model. The within-host infected-cell
trajectory `Ustar` is observed over `[d1, d2]`; `alpha` is the virion production rate per infected
cell, `clearance` the immune clearance rate of virions and `muV` their natural decay rate. The
between-host parameters are recruitment `Lambda`, transmission `beta`, natural mortality `mu`,
progression `pi`, exposed and infectious recovery `gamma1` and `gamma2`, and disease-induced death
coefficient `d`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.1, eqs. (2.17)–(2.20). -/
structure Params where
  /-- Recruitment rate `Λ`. -/
  Lambda : ℝ
  /-- Between-host transmission coefficient `β`. -/
  beta : ℝ
  /-- Virion production rate per infected cell `α`. -/
  alpha : ℝ
  /-- Immune clearance rate of virions `y`. -/
  clearance : ℝ
  /-- Natural virion decay rate `μ_v`. -/
  muV : ℝ
  /-- Beginning `d₁` of the infectious window. -/
  d1 : ℝ
  /-- End `d₂` of the infectious window. -/
  d2 : ℝ
  /-- Within-host infected-cell trajectory `U*`. -/
  Ustar : ℝ → ℝ
  /-- Natural host mortality rate `μ`. -/
  mu : ℝ
  /-- Progression rate `π` from exposed to infectious. -/
  pi : ℝ
  /-- Recovery rate `γ₁` from the exposed compartment. -/
  gamma1 : ℝ
  /-- Recovery rate `γ₂` from the infectious compartment. -/
  gamma2 : ℝ
  /-- Disease-induced death coefficient `d`. -/
  d : ℝ

/-- The viral-load weight
`N_h = α (∫_{d₁}^{d₂} U*(s) ds) / (y + μ_v)` supplied by the within-host model, the area under
the viral load curve over the infectious window `[d₁, d₂]`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.1, eq. (2.17). -/
def Params.Nh (P : Params) : ℝ :=
  P.alpha * (∫ s in P.d1..P.d2, P.Ustar s) / (P.clearance + P.muV)

/-- The biological assumptions: all rates are positive, the infectious window has positive length,
and the integrable within-host infected-cell trajectory is positive throughout that window.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.1. -/
def Params.Positive (P : Params) : Prop :=
  0 < P.Lambda ∧ 0 < P.beta ∧ 0 < P.alpha ∧ 0 < P.clearance ∧ 0 < P.muV ∧
    0 ≤ P.d1 ∧ P.d1 < P.d2 ∧ IntervalIntegrable P.Ustar volume P.d1 P.d2 ∧
    (∀ s ∈ Icc P.d1 P.d2, 0 < P.Ustar s) ∧ 0 < P.mu ∧ 0 < P.pi ∧
    0 < P.gamma1 ∧ 0 < P.gamma2 ∧ 0 < P.d

/-- The basic reproduction number as a function of the viral-load weight `n`, all between-host
parameters fixed: `n ↦ β n Λ π / (μ (μ + π + γ₁) (μ + γ₂ + d n))`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.3, eq. (2.26). -/
def Params.r0OfNh (P : Params) (n : ℝ) : ℝ :=
  P.beta * n * P.Lambda * P.pi /
    (P.mu * (P.mu + P.pi + P.gamma1) * (P.mu + P.gamma2 + P.d * n))

/-- The basic reproduction number
`R₀ = β N_h Λ π / (μ (μ + π + γ₁) (μ + γ₂ + d N_h))`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.3, eq. (2.26). -/
def Params.R0 (P : Params) : ℝ := P.r0OfNh P.Nh

/-- The SEI vector field
`(Λ - β N_h S I - μ S, β N_h S I - (μ + π + γ₁) E,
π E - (μ + γ₂ + d N_h) I)`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.1, eqs. (2.18)–(2.20). -/
def Params.field (P : Params) (x : State) : State :=
  ![P.Lambda - P.beta * P.Nh * x 0 * x 2 - P.mu * x 0,
    P.beta * P.Nh * x 0 * x 2 - (P.mu + P.pi + P.gamma1) * x 1,
    P.pi * x 1 - (P.mu + P.gamma2 + P.d * P.Nh) * x 2]

/-- A forward solution of the viral-load-weighted SEI model: `x` has derivative `field (x t)` at
every time `t ≥ 0`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.1, eqs. (2.18)–(2.20). -/
def Params.IsSolution (P : Params) (x : ℝ → State) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt x (P.field (x t)) t

/-- All three population coordinates are nonnegative.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.2. -/
def NonnegativeState (x : State) : Prop := ∀ i, 0 ≤ x i

/-- All three population coordinates are strictly positive.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Lemma 1. -/
def PositiveState (x : State) : Prop := ∀ i, 0 < x i

/-- The positively invariant region
`Ω = {(S, E, I) ∈ ℝ³₊ | S + E + I ≤ Λ / μ}`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Lemma 2. -/
def Params.feasibleRegion (P : Params) : Set State :=
  {x | NonnegativeState x ∧ x 0 + x 1 + x 2 ≤ P.Lambda / P.mu}

/-- The infection-free equilibrium `(Λ / μ, 0, 0)`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.3. -/
def Params.infectionFree (P : Params) : State := ![P.Lambda / P.mu, 0, 0]

/-- The endemic equilibrium. Writing
`I* = μ (R₀ - 1) / (β N_h)`, this is
`(Λ / (β N_h I* + μ), (μ + γ₂ + d N_h) I* / π, I*)`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.3. -/
def Params.endemic (P : Params) : State :=
  let Istar := P.mu * (P.R0 - 1) / (P.beta * P.Nh)
  ![P.Lambda / (P.beta * P.Nh * Istar + P.mu),
    (P.mu + P.gamma2 + P.d * P.Nh) * Istar / P.pi, Istar]

/-- A state is an equilibrium of the SEI field.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.3. -/
def Params.IsEquilibrium (P : Params) (e : State) : Prop := P.field e = 0

/-- A positive equilibrium is the only equilibrium in the open positive octant.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Theorem 6. -/
def Params.IsUniquePositiveEquilibrium (P : Params) (e : State) : Prop :=
  P.IsEquilibrium e ∧ PositiveState e ∧
    ∀ z, P.IsEquilibrium z → PositiveState z → z = e

/-- Lyapunov stability relative to a set `D` of biologically admissible initial states: solutions
from `D` that start close enough to `e` stay within any prescribed distance of `e`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.3 (Theorems 3 and 5). -/
def Params.IsLyapunovStableOn (P : Params) (D : Set State) (e : State) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, P.IsSolution x → x 0 ∈ D → dist (x 0) e < δ →
    ∀ t, 0 ≤ t → dist (x t) e < ε

/-- Local asymptotic stability relative to a set `D` of initial states: Lyapunov stability, and
every solution from `D` close enough to `e` converges to `e`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Theorem 3. -/
def Params.IsLocallyAsymptoticallyStableOn (P : Params) (D : Set State) (e : State) : Prop :=
  P.IsLyapunovStableOn D e ∧
    ∃ δ > 0, ∀ x, P.IsSolution x → x 0 ∈ D → dist (x 0) e < δ →
      Tendsto x atTop (𝓝 e)

/-- Global asymptotic stability relative to a set `D` of initial states: Lyapunov stability, and
every solution from `D` converges to `e`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Theorem 5. -/
def Params.IsGloballyAsymptoticallyStableOn (P : Params) (D : Set State) (e : State) : Prop :=
  P.IsLyapunovStableOn D e ∧
    ∀ x, P.IsSolution x → x 0 ∈ D → Tendsto x atTop (𝓝 e)

/-- Instability relative to a set `D` of biologically admissible initial states: `e` is not
Lyapunov stable relative to `D`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Theorem 3. -/
def Params.IsUnstableOn (P : Params) (D : Set State) (e : State) : Prop :=
  ¬P.IsLyapunovStableOn D e

/-- Positive invariance of a set under every forward solution.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Lemma 2. -/
def Params.IsPositivelyInvariant (P : Params) (D : Set State) : Prop :=
  ∀ x, P.IsSolution x → x 0 ∈ D → ∀ t, 0 ≤ t → x t ∈ D

/-- Attraction to the feasible region: every nonnegative solution eventually enters every
`ε`-enlargement of the population bound `S + E + I ≤ Λ / μ`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Lemma 2. -/
def Params.FeasibleRegionAttracts (P : Params) : Prop :=
  ∀ x, P.IsSolution x → NonnegativeState (x 0) → ∀ ε > 0,
    ∃ T ≥ 0, ∀ t ≥ T, x t 0 + x t 1 + x t 2 ≤ P.Lambda / P.mu + ε

/-- Replace the transmission coefficient while holding every other parameter fixed.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.4. -/
def Params.withBeta (P : Params) (beta : ℝ) : Params := { P with beta := beta }

/-- Replace the immune clearance rate `y` of virions while holding every other parameter fixed.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.1, eq. (2.17). -/
def Params.withClearance (P : Params) (y : ℝ) : Params := { P with clearance := y }

/-- Replace the within-host infected-cell trajectory `U*` while holding every other parameter
fixed.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.1, eq. (2.17). -/
def Params.withUstar (P : Params) (U : ℝ → ℝ) : Params := { P with Ustar := U }

/-- Two parameter sets share their between-host parameters `Λ, β, μ, π, γ₁, γ₂, d`; they may
differ in the within-host quantities `α, y, μ_v, d₁, d₂, U*`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.1. -/
def Params.SameBetweenHost (P Q : Params) : Prop :=
  Q.Lambda = P.Lambda ∧ Q.beta = P.beta ∧ Q.mu = P.mu ∧ Q.pi = P.pi ∧
    Q.gamma1 = P.gamma1 ∧ Q.gamma2 = P.gamma2 ∧ Q.d = P.d

/-- The transmission coefficient `β* = μ (μ + π + γ₁) (μ + γ₂ + d N_h) / (N_h Λ π)` at which
`R₀ = 1`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.4. -/
def Params.betaCritical (P : Params) : ℝ :=
  P.mu * (P.mu + P.pi + P.gamma1) * (P.mu + P.gamma2 + P.d * P.Nh) /
    (P.Nh * P.Lambda * P.pi)

/-- Forward transcritical bifurcation at `β = β*`, the transmission coefficient varying and every
other parameter fixed: `R₀ = 1` at `β*` and the endemic equilibrium meets the infection-free one
there; for `β < β*` the infection-free equilibrium is locally asymptotically stable and there is
no positive equilibrium; and for `β` slightly above `β*` the infection-free equilibrium is unstable
and the endemic equilibrium is the unique positive equilibrium and is locally asymptotically
stable.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.4, Theorem 8. -/
def Params.HasForwardTranscriticalBifurcation (P : Params) : Prop :=
  0 < P.betaCritical ∧ (P.withBeta P.betaCritical).R0 = 1 ∧
    (P.withBeta P.betaCritical).endemic = (P.withBeta P.betaCritical).infectionFree ∧
    (∀ beta, 0 < beta → beta < P.betaCritical →
      (P.withBeta beta).IsLocallyAsymptoticallyStableOn
          (P.withBeta beta).feasibleRegion (P.withBeta beta).infectionFree ∧
        ∀ z, (P.withBeta beta).IsEquilibrium z → ¬PositiveState z) ∧
    ∃ ε > 0, ∀ beta, P.betaCritical < beta → beta < P.betaCritical + ε →
      (P.withBeta beta).IsUnstableOn
          (P.withBeta beta).feasibleRegion (P.withBeta beta).infectionFree ∧
        (P.withBeta beta).IsUniquePositiveEquilibrium (P.withBeta beta).endemic ∧
        (P.withBeta beta).IsLocallyAsymptoticallyStableOn
          (P.withBeta beta).feasibleRegion (P.withBeta beta).endemic

/-- **Viral-load-weighted SEI model and its threshold dynamics.** Let the within-host infected-cell
trajectory $U^*$ be integrable and positive on an infectious window $[d_1, d_2]$ with
$0 \le d_1 < d_2$, and set $N_h = \alpha \int_{d_1}^{d_2} U^*(s)\,ds / (y + \mu_v)$. For positive
parameters, the model
$\dot S = \Lambda - \beta N_h S I - \mu S$, $\dot E = \beta N_h S I - (\mu + \pi + \gamma_1) E$,
$\dot I = \pi E - (\mu + \gamma_2 + d N_h) I$ satisfies:

* $N_h > 0$, and every solution with positive initial populations stays positive;
* $\Omega = \{(S, E, I) \in \mathbb{R}^3_+ : S + E + I \le \Lambda/\mu\}$ is positively
  invariant and attracts every nonnegative solution;
* with $R_0 = \beta N_h \Lambda \pi / (\mu(\mu + \pi + \gamma_1)(\mu + \gamma_2 + d N_h))$, the
  infection-free equilibrium $(\Lambda/\mu, 0, 0)$ is globally asymptotically stable in $\Omega$
  when $R_0 < 1$;
* when $R_0 > 1$ it is unstable, and the endemic equilibrium with
  $I^* = \mu(R_0 - 1)/(\beta N_h)$, $E^* = (\mu + \gamma_2 + d N_h) I^*/\pi$ and
  $S^* = \Lambda/(\beta N_h I^* + \mu)$ is the unique positive equilibrium;
* varying $\beta$ gives a forward transcritical bifurcation at $R_0 = 1$
  (`HasForwardTranscriticalBifurcation`);
* the within-host model enters the field and $R_0$ only through $N_h$; $R_0$ is strictly
  increasing in $N_h$; faster immune clearance $y$ of virions lowers $N_h$ and $R_0$; and so does a
  smaller infected-cell trajectory $U^*$, the route by which faster clearance of infected cells
  acts. The effect of the infected-cell clearance rate $x$ of the within-host model on $U^*$ is
  not stated.

The source shows the effect of the two clearance rates only in simulations (Section 2.6.3,
Figures 9–10); the monotonicity in $N_h$ stated here follows from (2.17) and (2.26). For
$R_0 > 1$ the source proves local stability of the endemic equilibrium only under an extra
Routh–Hurwitz condition (Theorem 6), so the statement claims that stability only near the
threshold, as in Theorem 8.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.1 (eqs. (2.17)–(2.20)), Lemmas 1–2, Section 2.3 (eq. (2.26),
Theorems 3, 5 and 6), Section 2.4 (Theorem 8) and Section 2.6.3 (Figures 9–10). -/
theorem_wanted viralLoadWeightedSEI_threshold_dynamics (P : Params) (hP : P.Positive) :
    0 < P.Nh ∧
      (∀ x, P.IsSolution x → PositiveState (x 0) →
        ∀ t, 0 ≤ t → PositiveState (x t)) ∧
      P.IsPositivelyInvariant P.feasibleRegion ∧ P.FeasibleRegionAttracts ∧
      P.IsEquilibrium P.infectionFree ∧
      (P.R0 < 1 →
        P.IsGloballyAsymptoticallyStableOn P.feasibleRegion P.infectionFree) ∧
      (1 < P.R0 →
        P.IsUnstableOn P.feasibleRegion P.infectionFree ∧
          P.IsUniquePositiveEquilibrium P.endemic) ∧
      P.HasForwardTranscriticalBifurcation ∧
      (∀ Q : Params, P.SameBetweenHost Q → Q.Nh = P.Nh → Q.field = P.field ∧ Q.R0 = P.R0) ∧
      StrictMonoOn P.r0OfNh (Ioi 0) ∧
      (∀ y₁ y₂, 0 < y₁ → y₁ < y₂ →
        (P.withClearance y₂).Nh < (P.withClearance y₁).Nh ∧
          (P.withClearance y₂).R0 < (P.withClearance y₁).R0) ∧
      ∀ U : ℝ → ℝ, IntervalIntegrable U volume P.d1 P.d2 →
        (∀ s ∈ Icc P.d1 P.d2, 0 < U s ∧ U s < P.Ustar s) →
          (P.withUstar U).Nh < P.Nh ∧ (P.withUstar U).R0 < P.R0

end

end WantedExt.Biology.ViralLoadWeightedSEIThresholdsWanted
