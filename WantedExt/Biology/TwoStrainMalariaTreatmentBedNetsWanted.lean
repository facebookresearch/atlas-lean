/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Two-strain malaria model with treatment failure and bed nets -/

@[expose] public section

namespace WantedExt.Biology.TwoStrainMalariaTreatmentBedNetsWanted

open Filter Topology

/-- Model parameters: $m$ female mosquitoes per human, $\beta$ the mosquito-to-human
transmission rate, $\alpha_j$ the human-to-mosquito transmission rate of strain $j$,
$c$ the bed-net efficacy, $\rho$ the resistant fraction of new infections, $\mu$ and $\xi$
the human and mosquito turnover rates, $\sigma_j$ the treatment rate, $\gamma_j$ the
recovery rate under treatment, $\epsilon_j$ the treatment-failure rate and $\omega$ the rate
of waning immunity. Strains are indexed by `Fin 2`: `0` is resistant, `1` sensitive. -/
structure Params where
  m : ℝ
  beta : ℝ
  alpha : Fin 2 → ℝ
  c : ℝ
  rho : ℝ
  mu : ℝ
  xi : ℝ
  sigma : Fin 2 → ℝ
  gamma : Fin 2 → ℝ
  eps : Fin 2 → ℝ
  omega : ℝ

/-- Source-backed parameter conditions: positive mosquito density, transmission and
turnover rates; bed-net efficacy $c \in [0, 1)$; resistant fraction $\rho \in [0, 1]$; and
nonnegative treatment, recovery, treatment-failure and waning rates (so the $\omega = 0$
case below is included). -/
structure ParamHyps (P : Params) : Prop where
  hm : 0 < P.m
  hbeta : 0 < P.beta
  halpha : ∀ j, 0 < P.alpha j
  hc0 : 0 ≤ P.c
  hc1 : P.c < 1
  hrho0 : 0 ≤ P.rho
  hrho1 : P.rho ≤ 1
  hmu : 0 < P.mu
  hxi : 0 < P.xi
  hsigma : ∀ j, 0 ≤ P.sigma j
  hgamma : ∀ j, 0 ≤ P.gamma j
  heps : ∀ j, 0 ≤ P.eps j
  homega : 0 ≤ P.omega

/-- $\Lambda = (1 - c) m \beta$, the biting-adjusted mosquito-to-human force of infection. -/
noncomputable def force (P : Params) : ℝ := (1 - P.c) * P.m * P.beta

/-- $a_j = (1 - c) \alpha_j$, the biting-adjusted human-to-mosquito transmission rate. -/
noncomputable def mosqForce (P : Params) (j : Fin 2) : ℝ := (1 - P.c) * P.alpha j

/-- $b_j = \sigma_j + \mu$, the total exit rate from untreated infection with strain $j$. -/
noncomputable def exitUntreated (P : Params) (j : Fin 2) : ℝ := P.sigma j + P.mu

/-- $k_j = \gamma_j + \epsilon_j + \mu$, the total exit rate from treatment for strain $j$. -/
noncomputable def exitTreated (P : Params) (j : Fin 2) : ℝ :=
  P.gamma j + P.eps j + P.mu

/-- $l_j = \gamma_j + \mu$. -/
noncomputable def ell (P : Params) (j : Fin 2) : ℝ := P.gamma j + P.mu

/-- $\sigma_j l_j + \mu k_j$, the determinant of the strain-$j$ transition block. -/
noncomputable def detStrain (P : Params) (j : Fin 2) : ℝ :=
  P.sigma j * ell P j + P.mu * exitTreated P j

/-- $\rho_r = \rho$, $\rho_s = 1 - \rho$: the fraction of new infections carrying each strain. -/
noncomputable def rhoStrain (P : Params) (j : Fin 2) : ℝ :=
  if j = 0 then P.rho else 1 - P.rho

/-- Strain-$j$ reproduction number
$\mathcal{R}_{0j} = \rho_j \Lambda a_j k_j / (\xi (\sigma_j l_j + \mu k_j))$. -/
noncomputable def R0strain (P : Params) (j : Fin 2) : ℝ :=
  rhoStrain P j * force P * mosqForce P j * exitTreated P j /
    (P.xi * detStrain P j)

/-- $\mathcal{R}_0 = \mathcal{R}_{0r} + \mathcal{R}_{0s}$, the reproduction number over a full
human–mosquito–human cycle. -/
noncomputable def R0closed (P : Params) : ℝ := R0strain P 0 + R0strain P 1

/-- Compartments `0, …, 7` are $s, i_r, i_s, \tau_r, \tau_s, r, x, y$: susceptible,
infected (resistant/sensitive), treated (resistant/sensitive) and immune humans,
then susceptible and infected mosquitoes. -/
abbrev State := Fin 8 → ℝ

/-- The physical state space: all compartments nonnegative, human proportions
$s + i_r + i_s + \tau_r + \tau_s + r = 1$ and mosquito proportions $x + y = 1$. -/
def IsPhysical (x : State) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 = 1) ∧ (x 6 + x 7 = 1)

/-- Right-hand side of the two-strain system: $\dot s = \mu - \Lambda s y - \mu s + \omega r$,
$\dot i_r = \rho \Lambda s y - b_r i_r + \epsilon_r \tau_r$,
$\dot i_s = (1 - \rho) \Lambda s y - b_s i_s + \epsilon_s \tau_s$,
$\dot \tau_r = \sigma_r i_r - k_r \tau_r$, $\dot \tau_s = \sigma_s i_s - k_s \tau_s$,
$\dot r = \gamma_r \tau_r + \gamma_s \tau_s - (\omega + \mu) r$,
$\dot x = \xi - (a_r i_r + a_s i_s) x - \xi x$ and
$\dot y = (a_r i_r + a_s i_s) x - \xi y$. -/
noncomputable def field (P : Params) (x : State) : State :=
  ![P.mu - force P * x 0 * x 7 - P.mu * x 0 + P.omega * x 5,
    P.rho * force P * x 0 * x 7 - exitUntreated P 0 * x 1 + P.eps 0 * x 3,
    (1 - P.rho) * force P * x 0 * x 7 - exitUntreated P 1 * x 2 + P.eps 1 * x 4,
    P.sigma 0 * x 1 - exitTreated P 0 * x 3,
    P.sigma 1 * x 2 - exitTreated P 1 * x 4,
    P.gamma 0 * x 3 + P.gamma 1 * x 4 - (P.omega + P.mu) * x 5,
    P.xi - (mosqForce P 0 * x 1 + mosqForce P 1 * x 2) * x 6 - P.xi * x 6,
    (mosqForce P 0 * x 1 + mosqForce P 1 * x 2) * x 6 - P.xi * x 7]

/-- The disease-free equilibrium $(s, i_r, i_s, \tau_r, \tau_s, r, x, y) = (1, 0, 0, 0, 0, 0, 1,
0)$. -/
def dfe : State := ![1, 0, 0, 0, 0, 0, 1, 0]

/-- $F$, the Jacobian of the new-infection terms in the infected variables
$(i_r, i_s, \tau_r, \tau_s, y)$ at the disease-free equilibrium. -/
noncomputable def nextGenF (P : Params) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![0, 0, 0, 0, P.rho * force P],
             ![0, 0, 0, 0, (1 - P.rho) * force P],
             ![0, 0, 0, 0, 0],
             ![0, 0, 0, 0, 0],
             ![mosqForce P 0, mosqForce P 1, 0, 0, 0]]

/-- $V$, the Jacobian of the transition terms in the infected variables
$(i_r, i_s, \tau_r, \tau_s, y)$ at the disease-free equilibrium. -/
noncomputable def nextGenV (P : Params) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![exitUntreated P 0, 0, -P.eps 0, 0, 0],
             ![0, exitUntreated P 1, 0, -P.eps 1, 0],
             ![-P.sigma 0, 0, exitTreated P 0, 0, 0],
             ![0, -P.sigma 1, 0, exitTreated P 1, 0],
             ![0, 0, 0, 0, P.xi]]

/-- $\rho(F V^{-1})$: the existing next-generation-matrix reproduction number of
`nextGenF` and `nextGenV`. -/
noncomputable def R0spec (P : Params) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 (nextGenF P) (nextGenV P)

/-- $s^* = (\mathcal{R}_0 \mu + \Lambda) / (\mathcal{R}_0 (\mu + \Lambda))$, the susceptible
fraction at coexistence. -/
noncomputable def sStar (P : Params) : ℝ :=
  (R0closed P * P.mu + force P) / (R0closed P * (P.mu + force P))

/-- $y^* = \mu (1 - s^*) / (\Lambda s^*)$, the infected mosquito fraction at coexistence. -/
noncomputable def yStar (P : Params) : ℝ :=
  P.mu * (1 - sStar P) / (force P * sStar P)

/-- $i_r^* = \rho \Lambda s^* y^* k_r / (\sigma_r l_r + \mu k_r)$, the resistant-strain infections
at the coexistence candidate. -/
noncomputable def irStar (P : Params) : ℝ :=
  P.rho * force P * sStar P * yStar P * exitTreated P 0 / detStrain P 0

/-- $i_s^* = (1 - \rho) \Lambda s^* y^* k_s / (\sigma_s l_s + \mu k_s)$, the sensitive-strain
infections at the coexistence candidate. -/
noncomputable def isStar (P : Params) : ℝ :=
  (1 - P.rho) * force P * sStar P * yStar P * exitTreated P 1 / detStrain P 1

/-- $\tau_r^* = \sigma_r i_r^* / k_r$, the resistant-strain treatments at the coexistence candidate.
-/
noncomputable def trStar (P : Params) : ℝ :=
  P.sigma 0 * irStar P / exitTreated P 0

/-- $\tau_s^* = \sigma_s i_s^* / k_s$, the sensitive-strain treatments at the coexistence candidate.
-/
noncomputable def tsStar (P : Params) : ℝ :=
  P.sigma 1 * isStar P / exitTreated P 1

/-- Immune humans at the coexistence candidate (from $\dot r = 0$ with $\omega = 0$). -/
noncomputable def rStar (P : Params) : ℝ :=
  (P.gamma 0 * trStar P + P.gamma 1 * tsStar P) / P.mu

/-- $x^* = 1 - y^*$, the susceptible mosquitoes at the coexistence candidate. -/
noncomputable def xStar (P : Params) : ℝ := 1 - yStar P

/-- The coexistence equilibrium candidate for $\omega = 0$, with $s^*$, $i_j^*$, $\tau_j^*$,
$r^*$, $x^*$ and $y^*$ as above. -/
noncomputable def coex (P : Params) : State :=
  ![sStar P, irStar P, isStar P, trStar P, tsStar P, rStar P, xStar P, yStar P]

/-- Lyapunov stability of $e$ for $x' = F x$ on an admissible set $S$: $e \in S$, and for
every $\epsilon > 0$ there is $\delta > 0$ such that every admissible initial state $x_0$
with $dist(x_0, e) < \delta$ has a global integral curve staying in $S$ and
$\epsilon$-close to $e$, and every integral curve of $F$ from $x_0$ on any forward interval
$[0, T]$ stays $\epsilon$-close to $e$. Curves are `IsIntegralCurveOn` curves on `Set.Icc 0 T`
for finite intervals and on `Set.Ici 0` for global ones. -/
def IsLyapunovStableOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V → V) (e : V) (S : Set V) : Prop :=
  e ∈ S ∧
  ∀ ε > 0, ∃ δ > 0, ∀ x0 ∈ S, dist x0 e < δ →
    (∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → V, IsIntegralCurveOn x (fun _ => F) (Set.Icc 0 T) →
      x 0 = x0 → ∀ t ∈ Set.Icc 0 T, dist (x t) e < ε) ∧
    (∃ x : ℝ → V, IsIntegralCurveOn x (fun _ => F) (Set.Ici 0) ∧ x 0 = x0 ∧
      ∀ t, 0 ≤ t → x t ∈ S ∧ dist (x t) e < ε)

/-- Local attractivity of $e$ for $x' = F x$ on an admissible set $S$: $e \in S$, and there
is $\delta > 0$ such that every admissible initial state $x_0$ with $dist(x_0, e) < \delta$
has a global integral curve staying in $S$ and tending to $e$ as $t \to \infty$, and
every global integral curve of $F$ from $x_0$ tends to $e$. -/
def IsLocallyAttractiveOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V → V) (e : V) (S : Set V) : Prop :=
  e ∈ S ∧
  ∃ δ > 0, ∀ x0 ∈ S, dist x0 e < δ →
    (∃ x : ℝ → V, IsIntegralCurveOn x (fun _ => F) (Set.Ici 0) ∧ x 0 = x0 ∧
      (∀ t, 0 ≤ t → x t ∈ S) ∧ Tendsto x atTop (𝓝 e)) ∧
    (∀ x : ℝ → V, IsIntegralCurveOn x (fun _ => F) (Set.Ici 0) → x 0 = x0 →
      Tendsto x atTop (𝓝 e))

/-- Local asymptotic stability on $S$: Lyapunov stable and locally attractive on $S$. -/
def IsLocallyAsymptoticallyStableOn {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (F : V → V) (e : V) (S : Set V) : Prop :=
  IsLyapunovStableOn F e S ∧ IsLocallyAttractiveOn F e S

/-- **Threshold and endemic equilibria of the two-strain malaria model with treatment
failure and bed nets.** The disease-free equilibrium is a physical equilibrium; the
next-generation matrix $F V^{-1}$ on $(i_r, i_s, \tau_r, \tau_s, y)$ has spectral radius
$\sqrt{\mathcal{R}_0}$ with $\mathcal{R}_0 = \mathcal{R}_{0r} + \mathcal{R}_{0s}$ the closed form
above, so $\mathcal{R}_0 < 1$ iff
$\rho(F V^{-1}) < 1$. The disease-free equilibrium is locally asymptotically stable for
$\mathcal{R}_0 < 1$ and unstable (not Lyapunov stable) for $\mathcal{R}_0 > 1$; nothing is asserted
at
$\mathcal{R}_0 = 1$. Bed nets act quadratically: $\mathcal{R}_0$ at efficacy $c$ is $(1 - c)^2$
times
$\mathcal{R}_0$ without bed nets.

For $\omega = 0$, every physical equilibrium with $y^* > 0$ satisfies
$i_j^* = \rho_j \Lambda s^* y^* k_j / (\sigma_j l_j + \mu k_j) = \xi \mathcal{R}_{0j} s^* y^* / a_j$
and
$\tau_j^* = \sigma_j i_j^* / k_j$. For $0 < \rho < 1$ both strains are present at every such
equilibrium, the only one is the coexistence equilibrium above, and one exists iff
$\mathcal{R}_0 > 1$. Single-strain endemic equilibria (one of $i_r^*$, $i_s^*$ zero) occur only
for $\rho \in \{0, 1\}$; there only one strain is transmitted and $\mathcal{R}_0$ equals that
strain's $\mathcal{R}_{0j}$. For $\omega > 0$ the susceptible equation instead gives
$y^* = (\mu (1 - s^*) + \omega r^*) / (\Lambda s^*)$ wherever $\Lambda s^* \neq 0$.

Positivity of $m$, $\beta$, $\alpha$, $\mu$, $\xi$ and nonnegativity of $\sigma$, $\gamma$,
$\epsilon$, $\omega$ supply
the source's parameter conditions; the page states $c \in [0, 1)$ and $\rho \in [0, 1]$
explicitly. Stability is stated in local form (P. van den Driessche and J. Watmough,
Theorem 2): the source states global asymptotic stability in its Theorem 1, whose
Appendix 1 proof covers only the special case $\omega = 0$. Physical means nonnegative
compartments with $s + i_r + i_s + \tau_r + \tau_s + r = 1$ and $x + y = 1$; stability
requires a global solution in the physical space from every sufficiently close physical
initial state, with all forward solution intervals staying close (Lyapunov) and all global
solutions converging (attractive).

Sources:
- O. C. Collins, K. J. Duffy, "A mathematical model for the dynamics and control of malaria in Nigeria", Infectious Disease Modelling 7 (2022) 728–741, Section 2 (models (1)–(2)), Section 3.1 (equations (3)–(8), Theorem 1) and Appendix 1, `https://doi.org/10.1016/j.idm.2022.10.005`.
- P. van den Driessche and J. Watmough, "Reproduction numbers and sub-threshold endemic equilibria for compartmental models of disease transmission", _Mathematical Biosciences_ 180 (2002), 29–48, Theorem 2 (local asymptotic stability for `$\mathcal{R}_0 < 1$` and instability for `$\mathcal{R}_0 > 1$`), `https://doi.org/10.1016/S0025-5564(02)00108-6`. -/
public theorem_wanted dfe_threshold_and_endemic_equilibria (P : Params)
    (hP : ParamHyps P) :
    (IsPhysical dfe ∧ field P dfe = 0) ∧
    (R0spec P) ^ 2 = R0closed P ∧
    (R0closed P < 1 ↔ R0spec P < 1) ∧
    (R0closed P < 1 → IsLocallyAsymptoticallyStableOn (field P) dfe {x | IsPhysical x}) ∧
    (1 < R0closed P → ¬ IsLyapunovStableOn (field P) dfe {x | IsPhysical x}) ∧
    R0closed P = (1 - P.c) ^ 2 * R0closed { P with c := 0 } ∧
    (P.omega = 0 → ∀ e, IsPhysical e → field P e = 0 → 0 < e 7 →
      e 1 = P.rho * force P * e 0 * e 7 * exitTreated P 0 / detStrain P 0 ∧
      e 1 = P.xi * R0strain P 0 * e 0 * e 7 / mosqForce P 0 ∧
      e 2 = (1 - P.rho) * force P * e 0 * e 7 * exitTreated P 1 / detStrain P 1 ∧
      e 2 = P.xi * R0strain P 1 * e 0 * e 7 / mosqForce P 1 ∧
      e 3 = P.sigma 0 * e 1 / exitTreated P 0 ∧
      e 4 = P.sigma 1 * e 2 / exitTreated P 1) ∧
    (P.omega = 0 → 0 < P.rho → P.rho < 1 →
      (∀ e, IsPhysical e → field P e = 0 → 0 < e 7 → 0 < e 1 ∧ 0 < e 2) ∧
      (∀ e, IsPhysical e → field P e = 0 → 0 < e 7 → e = coex P) ∧
      ((∃ e, IsPhysical e ∧ field P e = 0 ∧ 0 < e 7) ↔ 1 < R0closed P)) ∧
    (P.omega = 0 → ∀ e, IsPhysical e → field P e = 0 → 0 < e 7 →
      e 1 = 0 ∨ e 2 = 0 → P.rho = 0 ∨ P.rho = 1) ∧
    (P.omega = 0 → P.rho = 0 →
      (∀ e, IsPhysical e → field P e = 0 → 0 < e 7 → e 1 = 0) ∧ R0closed P = R0strain P 1) ∧
    (P.omega = 0 → P.rho = 1 →
      (∀ e, IsPhysical e → field P e = 0 → 0 < e 7 → e 2 = 0) ∧ R0closed P = R0strain P 0) ∧
    (0 < P.omega → ∀ e, IsPhysical e → field P e = 0 → force P * e 0 ≠ 0 →
      e 7 = (P.mu * (1 - e 0) + P.omega * e 5) / (force P * e 0))

end WantedExt.Biology.TwoStrainMalariaTreatmentBedNetsWanted
