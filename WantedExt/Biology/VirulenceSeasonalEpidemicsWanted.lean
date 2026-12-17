/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Virulence and seasonal epidemic dynamics

Two statements to prove about directly transmitted infections. The exact hypotheses and
conclusions are in the docstrings of the two statements, whose Source paragraphs say which parts
of them the cited works state.

1. **Optimal virulence under a transmission–virulence trade-off.** Let $N > 0$, $\mu > 0$ and
   $\gamma \ge 0$, and let the transmission rate $\beta$ be a function of the virulence with
   $\beta(0) = 0$, $\beta' > 0$ on $[0, \infty)$, $\beta'' < 0$ on $(0, \infty)$ and
   $\beta'(\alpha) \to 0$ as $\alpha \to \infty$.
   Then the equation $\beta'(\alpha) = \beta(\alpha) / (\mu + \gamma + \alpha)$ has exactly one
   positive root $\alpha^*$; this root strictly maximizes the basic reproduction number
   $\beta(\alpha) N / (\mu + \gamma + \alpha)$ over $\alpha \ge 0$, and every rare mutant of
   another virulence $\alpha \ge 0$ has negative invasion exponent against it; against a
   resident of positive virulence, a rare mutant has positive invasion exponent exactly when its
   basic reproduction number is the larger one; and $\alpha^*$ strictly increases with
   $\mu + \gamma$.
2. **Earn–Rohani–Bolker–Grenfell recruitment scaling.** In the seasonally forced SEIR system with
   birth rate $\nu > 0$, vaccinated fraction $p < 1$ of newborns and transmission rate
   $\beta_0 \varphi(t)$, two parameter choices with the same product $\beta_0 \nu (1 - p)$ have
   solutions that correspond exactly under an explicit affine rescaling of the four classes, for
   every forcing profile $\varphi$ and every set of times.

## References

- R. M. Anderson and R. M. May, *Coevolution of hosts and parasites*, Parasitology 85 (1982),
  411–426 (p. 416; equations (9) to (11), p. 417; equation (12), p. 418; pp. 420–421). Credited
  for the model and the basic reproduction number of the first statement.
- J. J. Bull and A. S. Lauring, *Theory and empiricism in virulence evolution*, PLoS Pathog. 10
  (2014), e1004387 (p. 1; Figure 1, p. 2). Credited for the form of that basic reproduction
  number, for part 1 of the first statement, which it describes graphically, and for the
  maximum of the basic reproduction number in part 2.
- M. A. Nowak and K. Sigmund, *Super- and coinfection: the two extremes*, in U. Dieckmann,
  J. A. J. Metz, M. W. Sabelis and K. Sigmund (eds.), *Adaptive Dynamics of Infectious Diseases:
  In Pursuit of Virulence Management*, Cambridge Univ. Press, 2002, 124–137 (Box 9.1,
  pp. 126–127). Credited for the invasion clauses of parts 2 and 3 of the first statement when
  $\gamma = 0$.
- C. E. Cressler, D. V. McLeod, C. Rozins, J. van den Hoogen and T. Day, *The adaptive evolution
  of virulence: a review of theoretical predictions and empirical tests*, Parasitology 143
  (2016), 915–930 (section Host mortality). Credited for part 4 of the first statement when only
  $\mu$ changes.
- D. J. D. Earn, P. Rohani, B. M. Bolker and B. T. Grenfell, *A simple model for complex dynamical
  transitions in epidemics*, Science 287 (2000), 667–670 (p. 667; note 5, p. 669; note 9,
  pp. 669–670). Credited for the seasonally forced SEIR system and for the special cases of the
  recruitment scaling statement that its Source paragraph names.
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Biology.VirulenceSeasonalEpidemicsWanted

/-! ## Evolution of virulence under a transmission–virulence trade-off -/

/-- **Optimal virulence under a transmission–virulence trade-off, as a statement to prove.**

Let $N > 0$ be a real number (the disease-free host density) and let $\beta$, $\beta'$ and
$\beta''$ be real functions on $\mathbb{R}$. Here $\beta(\alpha)$ is the transmission rate of a
strain of virulence (disease-induced host mortality) $\alpha$, and the assumptions below make
$\beta'$ and $\beta''$ its first two derivatives on $[0, \infty)$. Assume that

- for every $a \ge 0$, the function $\beta$ has derivative $\beta'(a)$ at $a$ and the function
  $\beta'$ has derivative $\beta''(a)$ at $a$, both relative to $[0, \infty)$, that is, the right
  derivative when $a = 0$ and the ordinary derivative when $a > 0$;
- $\beta(0) = 0$;
- $\beta'(a) > 0$ for every $a \ge 0$, and $\beta''(a) < 0$ for every $a > 0$;
- $\beta'(a) \to 0$ as $a \to \infty$.

For real numbers $\mu$, $\gamma$, $\alpha$ and $\alpha'$ put
$$R_0(\mu, \gamma, \alpha) = \frac{\beta(\alpha) N}{\mu + \gamma + \alpha},$$
the basic reproduction number of a strain of virulence $\alpha$ under natural host mortality
$\mu$ and recovery rate $\gamma$, and
$$\rho(\mu, \gamma, \alpha, \alpha') =
\beta(\alpha') \cdot \frac{\mu + \gamma + \alpha}{\beta(\alpha)} - (\mu + \gamma + \alpha'),$$
the invasion exponent of a rare mutant strain of virulence $\alpha'$ against a resident strain of
virulence $\alpha$. Then the following four parts hold.

1. (Tangency.) For all $\mu > 0$ and $\gamma \ge 0$ there is exactly one $\alpha^* > 0$ with
   $\beta'(\alpha^*) = \beta(\alpha^*) / (\mu + \gamma + \alpha^*)$.
2. (Evolutionary stability.) If $\mu > 0$, $\gamma \ge 0$, $\alpha^* > 0$ and
   $\beta'(\alpha^*) = \beta(\alpha^*) / (\mu + \gamma + \alpha^*)$, then every $\alpha \ge 0$
   with $\alpha \ne \alpha^*$ satisfies $R_0(\mu, \gamma, \alpha) < R_0(\mu, \gamma, \alpha^*)$
   and $\rho(\mu, \gamma, \alpha^*, \alpha) < 0$.
3. (Invasion criterion.) If $\mu > 0$, $\gamma \ge 0$, $\alpha > 0$ and $\alpha' \ge 0$, then
   $\rho(\mu, \gamma, \alpha, \alpha') > 0$ if and only if
   $R_0(\mu, \gamma, \alpha) < R_0(\mu, \gamma, \alpha')$.
4. (Comparative statics.) If $\mu_1, \mu_2 > 0$, $\gamma_1, \gamma_2 \ge 0$ and
   $\mu_1 + \gamma_1 < \mu_2 + \gamma_2$, and if $a_1, a_2 > 0$ satisfy
   $\beta'(a_i) = \beta(a_i) / (\mu_i + \gamma_i + a_i)$ for $i = 1, 2$, then $a_1 < a_2$.

Source: the model is that of R. M. Anderson and R. M. May, *Coevolution of hosts and parasites*,
Parasitology 85 (1982), 411–426. $R_0$ is their basic reproductive rate (equation (12), p. 418)
of the host–parasite model of their equations (9) to (11) (p. 417), with their $b$ and $v$
written $\mu$ and $\gamma$, in the form that J. J. Bull and A. S. Lauring, *Theory and empiricism
in virulence evolution*, PLoS Pathog. 10 (2014), e1004387 (p. 1), give for it. Anderson and May
do not prove parts 1 to 4. For two strains of an always lethal infection they state that the
strain with the smaller $(\alpha + b) / \beta$ wins (p. 416), and for a trade-off between
virulence and recovery rate, with $\beta$ held constant, they place the maximum of $R_0$ where
the recovery rate has derivative $-1$ as a function of the virulence (pp. 420–421).

Part 1 is, written as an equation, the tangency that Bull and Lauring describe graphically in
the caption of their Figure 1, panel B (p. 2). There $R_0$ is proportional to the transmission
rate divided by the sum of the recovery and mortality rates; once the trade-off curve is moved
along the mortality axis by the recovery rate, $R_0$ at each of its points is proportional to the
slope of the segment joining that point to the origin, so $R_0$ is largest where a line through
the origin touches the curve. That maximum is the $R_0$ clause of part 2. In part 1 the curve is
moved by $\mu + \gamma$, as the denominator of $R_0$ above requires.

For $\gamma = 0$, the invasion clauses of parts 2 and 3 rest on M. A. Nowak and
K. Sigmund, *Super- and coinfection: the two extremes*, in U. Dieckmann, J. A. J. Metz,
M. W. Sabelis and K. Sigmund (eds.), *Adaptive Dynamics of Infectious Diseases: In Pursuit of
Virulence Management*, Cambridge Univ. Press, 2002, 124–137 (Box 9.1, pp. 126–127), for a model
with background mortality and no recovery. There a strain can invade the endemic equilibrium of
another exactly when its transmission rate divided by the sum of background mortality and
virulence is the larger one (condition (f), which they identify with the sign of a transversal
eigenvalue), so that in the end only one strain, the one of maximal $R_0$, persists; and when
transmission is tied to virulence, an intermediate virulence that maximizes $R_0$ can be the one
selected. With $\gamma = 0$, $\rho$ is that eigenvalue, computed from their equations (c) and
(d).

Part 4 when only $\mu$ changes is the prediction that C. E. Cressler, D. V. McLeod, C. Rozins,
J. van den Hoogen and T. Day, *The adaptive evolution of virulence: a review of theoretical
predictions and empirical tests*, Parasitology 143 (2016), 915–930 (section Host mortality),
report as standard in trade-off theory: under a trade-off between transmission and virulence, a
higher background mortality of the host selects for a higher virulence.

The sources do not prove the existence or uniqueness of $\alpha^*$ under the hypotheses above,
the invasion clauses of parts 2 and 3 for $\gamma > 0$, or part 4 when $\gamma$ changes. The
hypotheses on $\beta$ and the exact form of parts 1 to 4 are this file's formulation. -/
theorem_wanted anderson_may_optimal_virulence
    (β β' β'' : ℝ → ℝ) (N : ℝ) (hN : 0 < N)
    (hβ : ∀ a : ℝ, 0 ≤ a → HasDerivWithinAt β (β' a) (Set.Ici 0) a)
    (hβ' : ∀ a : ℝ, 0 ≤ a → HasDerivWithinAt β' (β'' a) (Set.Ici 0) a)
    (hβ0 : β 0 = 0) (hdβ_pos : ∀ a : ℝ, 0 ≤ a → 0 < β' a)
    (hd2β_neg : ∀ a : ℝ, 0 < a → β'' a < 0) (hdβ_lim : Tendsto β' atTop (𝓝 0)) :
    let R₀ := fun μ γ α : ℝ => β α * N / (μ + γ + α)
    let invasion := fun μ γ α α' : ℝ => β α' * ((μ + γ + α) / β α) - (μ + γ + α')
    (∀ μ γ : ℝ, 0 < μ → 0 ≤ γ → ∃! αs : ℝ, 0 < αs ∧ β' αs = β αs / (μ + γ + αs)) ∧
    (∀ μ γ αs : ℝ, 0 < μ → 0 ≤ γ → 0 < αs → β' αs = β αs / (μ + γ + αs) →
      ∀ α : ℝ, 0 ≤ α → α ≠ αs →
        R₀ μ γ α < R₀ μ γ αs ∧
        invasion μ γ αs α < 0) ∧
    (∀ μ γ α α' : ℝ, 0 < μ → 0 ≤ γ → 0 < α → 0 ≤ α' →
      (0 < invasion μ γ α α' ↔
        R₀ μ γ α < R₀ μ γ α')) ∧
    ∀ μ₁ γ₁ μ₂ γ₂ a₁ a₂ : ℝ, 0 < μ₁ → 0 ≤ γ₁ → 0 < μ₂ → 0 ≤ γ₂ → μ₁ + γ₁ < μ₂ + γ₂ →
      0 < a₁ → β' a₁ = β a₁ / (μ₁ + γ₁ + a₁) → 0 < a₂ → β' a₂ = β a₂ / (μ₂ + γ₂ + a₂) →
      a₁ < a₂

/-! ## Earn–Rohani–Bolker–Grenfell seasonal forcing -/

/-- **Seasonally forced SEIR system with vaccination.**

Let $\mu$, $\sigma$, $\gamma$, $\nu$, $p$ and $\beta_0$ be real numbers, let $\varphi$ be a real
function on $\mathbb{R}$, let $D$ be a set of real numbers, and let $S$, $E$, $I$ and $R$ be real
functions on $\mathbb{R}$. This is the condition that, for every $t \in D$,
$$S'(t) = \nu (1 - p) - (\beta_0 \varphi(t) I(t) + \mu) S(t), \qquad
E'(t) = \beta_0 \varphi(t) I(t) S(t) - (\sigma + \mu) E(t),$$
$$I'(t) = \sigma E(t) - (\gamma + \mu) I(t), \qquad R'(t) = \nu p + \gamma I(t) - \mu R(t),$$
where each derivative at $t$ is taken relative to $D$: for example, $S'(t)$ stands for the limit
of $(S(s) - S(t)) / (s - t)$ as $s$ tends to $t$ through points of $D$ other than $t$. At a point
of $D$ that is not a limit point of $D$ this requirement holds whatever the stated value.

The functions $S$, $E$, $I$ and $R$ are the susceptible, latent, infectious and recovered
classes; $\nu$ is the birth rate, $p$ the vaccinated fraction of newborns, $\mu$ the per-capita
death rate, $\sigma$ the rate of leaving the latent class, $\gamma$ the recovery rate, and
$\beta_0 \varphi(t)$ the transmission rate at time $t$, with $\varphi$ the forcing profile.

Source: D. J. D. Earn, P. Rohani, B. M. Bolker and B. T. Grenfell, *A simple model for complex
dynamical transitions in epidemics*, Science 287 (2000), 667–670. The equations for $E$ and $I$
are their equations (1b) and (1c) (note 5, p. 669), and those for $S$ and $R$ are their (1a) and
(1d) in the form they take under vaccination of a fraction $p$ of newborns (note 9, p. 669), with
their seasonally varying transmission rate written as $\beta_0 \varphi(t)$. The solution notion,
with derivatives relative to $D$, is chosen here. -/
def IsSeasonalSEIRSolution (μ σ γ ν p β₀ : ℝ) (φ : ℝ → ℝ) (D : Set ℝ) (S E I R : ℝ → ℝ) :
    Prop :=
  ∀ t ∈ D,
    HasDerivWithinAt S (ν * (1 - p) - (β₀ * φ t * I t + μ) * S t) D t ∧
    HasDerivWithinAt E (β₀ * φ t * I t * S t - (σ + μ) * E t) D t ∧
    HasDerivWithinAt I (σ * E t - (γ + μ) * I t) D t ∧
    HasDerivWithinAt R (ν * p + γ * I t - μ * R t) D t

/-- **Earn–Rohani–Bolker–Grenfell recruitment scaling, as a statement to prove.**

Fix real numbers $\mu > 0$, $\sigma$ and $\gamma$, a real function $\varphi$ on $\mathbb{R}$ (the
forcing profile) and a set $D$ of real numbers (the times). For real numbers $\nu$, $p$ and
$\beta_0$ (birth rate, vaccinated fraction of newborns and baseline transmission rate), say that
real functions $S$, $E$, $I$ and $R$ on $\mathbb{R}$ solve the seasonally forced SEIR system with
parameters $(\nu, p, \beta_0)$ when, for every $t \in D$,
$$S'(t) = \nu (1 - p) - (\beta_0 \varphi(t) I(t) + \mu) S(t), \qquad
E'(t) = \beta_0 \varphi(t) I(t) S(t) - (\sigma + \mu) E(t),$$
$$I'(t) = \sigma E(t) - (\gamma + \mu) I(t), \qquad R'(t) = \nu p + \gamma I(t) - \mu R(t),$$
where each derivative at $t$ is taken relative to $D$: for example, $S'(t)$ stands for the limit
of $(S(s) - S(t)) / (s - t)$ as $s$ tends to $t$ through points of $D$ other than $t$. At a point
of $D$ that is not a limit point of $D$ this requirement holds whatever the stated value.

Let $(\nu_1, p_1, \beta_1)$ and $(\nu_2, p_2, \beta_2)$ be triples of real numbers with
$\nu_1, \nu_2 > 0$, $p_1, p_2 < 1$ and $\beta_1 \nu_1 (1 - p_1) = \beta_2 \nu_2 (1 - p_2)$, and put
$$\kappa = \frac{\nu_1 (1 - p_1)}{\nu_2 (1 - p_2)}, \qquad
c = \frac{\nu_1 p_1 - \kappa \nu_2 p_2}{\mu}.$$
Then for all real functions $S$, $E$, $I$ and $R$ on $\mathbb{R}$, the functions $S$, $E$, $I$,
$R$ solve the system with parameters $(\nu_1, p_1, \beta_1)$ if and only if the functions
$t \mapsto S(t) / \kappa$, $t \mapsto E(t) / \kappa$, $t \mapsto I(t) / \kappa$ and
$t \mapsto (R(t) - c) / \kappa$, in this order, solve it with parameters $(\nu_2, p_2, \beta_2)$.

Source: D. J. D. Earn, P. Rohani, B. M. Bolker and B. T. Grenfell, *A simple model for complex
dynamical transitions in epidemics*, Science 287 (2000), 667–670. In note 9 (pp. 669–670) they
give this change of variables when $\nu_2 = \nu_1$, $p_2 = 0$ and $\beta_2 = \beta_1 (1 - p_1)$:
once $\nu_1 p_1 / \mu$ is subtracted from the recovered class and all four classes of the
vaccinated system are divided by $1 - p_1$, the new variables satisfy the equations without
vaccination, with the transmission rate multiplied by $1 - p_1$. The same note says, without a
separate change of variables, that multiplying the birth rate by a factor has the same effect on
the dynamics as multiplying the mean transmission rate by that factor; and the main text (p. 667)
says that a change in the recruitment rate $\nu (1 - p)$ acts as a change in the mean
transmission rate, whatever the form of the forcing profile. The source does not state
the case of two arbitrary triples or the converse direction separately, and does not treat
derivatives relative to an arbitrary set $D$ of times; the exact form above, including $\kappa$
and $c$, is this file's formulation. -/
theorem_wanted earn_rohani_bolker_grenfell_recruitment_scaling
    (μ σ γ : ℝ) (hμ : 0 < μ) (φ : ℝ → ℝ) (D : Set ℝ)
    (ν₁ p₁ β₁ ν₂ p₂ β₂ : ℝ) (hν₁ : 0 < ν₁) (hp₁ : p₁ < 1) (hν₂ : 0 < ν₂) (hp₂ : p₂ < 1)
    (hβ : β₁ * (ν₁ * (1 - p₁)) = β₂ * (ν₂ * (1 - p₂)))
    (S E I R : ℝ → ℝ) :
    let κ := ν₁ * (1 - p₁) / (ν₂ * (1 - p₂))
    let c := (ν₁ * p₁ - κ * ν₂ * p₂) / μ
    IsSeasonalSEIRSolution μ σ γ ν₁ p₁ β₁ φ D S E I R ↔
      IsSeasonalSEIRSolution μ σ γ ν₂ p₂ β₂ φ D (fun t => S t / κ) (fun t => E t / κ)
        (fun t => I t / κ) (fun t => (R t - c) / κ)

end WantedExt.Biology.VirulenceSeasonalEpidemicsWanted
