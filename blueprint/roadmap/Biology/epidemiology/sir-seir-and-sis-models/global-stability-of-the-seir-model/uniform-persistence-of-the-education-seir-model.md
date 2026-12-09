# Uniform persistence of the education SEIR model

This page concerns the SEIR model with Holling type II (saturated) incidence and an educated (counselled) infected class. It asks for which values of the basic reproduction number the disease persists uniformly in the population.

Let $S, E, I_u, I_e, R \ge 0$ be susceptible, exposed, uneducated infected, educated (counselled) infected and recovered individuals, with recruitment $\Pi > 0$, natural death $\mu > 0$, progression rate $\kappa$, education rate $\sigma$, recovery rates $\gamma_1, \gamma_2$, disease-induced death rates $\delta_1, \delta_2$, transmission rate $\beta$, saturation constants $\alpha_1, \alpha_2 \ge 0$ and relative infectiousness $\eta \in [0,1)$ of educated infected. All other rates are nonnegative; in addition, the education rate satisfies $\sigma > 0$ and the recovery rates satisfy $\gamma_1 + \gamma_2 > 0$. The Holling type II force of infection is

$$\lambda = \beta\Big(\frac{I_u}{1 + \alpha_1 I_u} + \frac{\eta I_e}{1 + \alpha_2 I_e}\Big),$$

and

$$\dot S = \Pi - (\mu + \lambda)S, \quad \dot E = \lambda S - k_1 E, \quad \dot I_u = \kappa E - k_2 I_u, \quad \dot I_e = \sigma I_u - k_3 I_e, \quad \dot R = \gamma_1 I_u + \gamma_2 I_e - \mu R,$$

with $k_1 = \mu + \kappa$, $k_2 = \mu + \sigma + \gamma_1 + \delta_1$, $k_3 = \mu + \gamma_2 + \delta_2$, on the positively invariant region $\mathcal D = \{S + E + I_u + I_e + R \le \Pi/\mu\}$. The disease-free equilibrium is $\mathcal E_0 = (\Pi/\mu, 0,0,0,0)$ and

$$\mathcal R_0 = \frac{\beta \Pi \kappa (k_3 + \eta\sigma)}{\mu k_1 k_2 k_3}.$$

The system is uniformly persistent in the interior of $\mathcal D$ if there is a constant $c > 0$ such that every solution starting in the interior of $\mathcal D$ satisfies $\liminf_{t\to\infty} X(t) \ge c$ for each of $X = S, E, I_u, I_e, R$.

**Theorem.** The system is uniformly persistent in the interior of $\mathcal D$ if and only if $\mathcal R_0 > 1$.

## Depends on

None.

## Proof depends on

- [SEIR disease-free equilibrium is globally stable](seir-disease-free-equilibrium-is-globally-stable.md)

## Expansion

The hypotheses $\sigma > 0$ and $\gamma_1 + \gamma_2 > 0$ do not appear in the cited statement, which allows all rates to be nonnegative; they repair it. If $\sigma = 0$, the educated class has no inflow and $I_e(t) = I_e(0)e^{-k_3 t} \to 0$. If $\gamma_1 = \gamma_2 = 0$, the recovered class has no inflow and $R(t) = R(0)e^{-\mu t} \to 0$. In either case no solution stays bounded away from zero in every compartment, whatever the value of $\mathcal R_0$.

Under the hypotheses, the result follows from instability of $\mathcal E_0$ for $\mathcal R_0 > 1$ and a uniform persistence theorem. For $\mathcal R_0 \le 1$, every solution tends to $\mathcal E_0$ by [SEIR disease-free equilibrium is globally stable](seir-disease-free-equilibrium-is-globally-stable.md), so the infected classes do not stay bounded away from zero.

## Sources

- M. A. Safi, S. M. Garba, "Global stability analysis of SEIR model with Holling type II incidence function", Computational and Mathematical Methods in Medicine 2012 (2012) 826052, Theorem 5, <https://doi.org/10.1155/2012/826052>, PMCID PMC3474276.
