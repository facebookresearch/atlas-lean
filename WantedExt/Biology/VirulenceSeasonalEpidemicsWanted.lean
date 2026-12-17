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
conclusions are in the docstrings of the two statements.

1. **Anderson–May optimal virulence.** Let $N > 0$, $\mu > 0$ and $\gamma \ge 0$, and let the
   transmission rate $\beta$ be a function of the virulence with $\beta(0) = 0$, $\beta' > 0$ on
   $[0, \infty)$, $\beta'' < 0$ on $(0, \infty)$ and $\beta'(\alpha) \to 0$ as $\alpha \to \infty$.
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
  411–426 (not read; unverified). Credited for the Anderson–May statement.
- M. A. Nowak and R. M. May, *Superinfection and the evolution of parasite virulence*,
  Proc. R. Soc. Lond. B 255 (1994), 81–89 (not read; unverified). Credited for the Anderson–May
  statement.
- D. J. D. Earn, P. Rohani, B. M. Bolker and B. T. Grenfell, *A simple model for complex dynamical
  transitions in epidemics*, Science 287 (2000), 667–670, notes 5 and 9 (not read; unverified).
  Credited for the seasonally forced SEIR system and the recruitment scaling statement.
- I. B. Schwartz and H. L. Smith, *Infinite subharmonic bifurcation in an SEIR epidemic model*,
  J. Math. Biol. 18 (1983), 233–253 (not read; unverified). Background on the seasonally forced
  SEIR model; neither statement is attributed to it.
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Biology.VirulenceSeasonalEpidemicsWanted

/-! ## Anderson–May evolution of virulence -/

/-- **Anderson–May optimal virulence, as a statement to prove.**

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
virulence $\alpha$. Then the following four statements hold.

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

Source: credited to R. M. Anderson and R. M. May, *Coevolution of hosts and parasites*,
Parasitology 85 (1982), 411–426 (not read; unverified), and to M. A. Nowak and R. M. May,
*Superinfection and the evolution of parasite virulence*, Proc. R. Soc. Lond. B 255 (1994),
81–89 (not read; unverified). Which of statements 1 to 4 each work contains, and under which
hypotheses, has not been checked; the hypotheses on $\beta$ and the exact form of statements 1
to 4 are this file's formulation. -/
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

Source: derived here. The equations encode the seasonally forced SEIR model with vaccination
credited to D. J. D. Earn, P. Rohani, B. M. Bolker and B. T. Grenfell, *A simple model for
complex dynamical transitions in epidemics*, Science 287 (2000), 667–670, notes 5 and 9
(not read; unverified); agreement with that source has not been checked. -/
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

Source: credited to D. J. D. Earn, P. Rohani, B. M. Bolker and B. T. Grenfell, *A simple model
for complex dynamical transitions in epidemics*, Science 287 (2000), 667–670, notes 5 and 9
(not read; unverified). Whether those notes state this rescaling, in particular the shift $c$ of
the recovered class and the arbitrary set $D$ of times, has not been checked; the exact form
above is this file's formulation. -/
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
