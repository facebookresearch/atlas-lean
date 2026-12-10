# Existence of an endemic SEIR equilibrium

This page concerns the SEIR model with Holling type II (saturated) incidence and an educated (counselled) infected class. It asks when the model has an endemic equilibrium, that is, an equilibrium at which the disease is present.

Let $S, E, I_u, I_e, R \ge 0$ be susceptible, exposed, uneducated infected, educated (counselled) infected and recovered individuals, with recruitment $\Pi > 0$, natural death $\mu > 0$, progression rate $\kappa$, education rate $\sigma$, recovery rates $\gamma_1, \gamma_2$, disease-induced death rates $\delta_1, \delta_2$, transmission rate $\beta$, saturation constants $\alpha_1, \alpha_2 \ge 0$ and relative infectiousness $\eta \in [0,1)$ of educated infected. All other rates are nonnegative. The Holling type II force of infection is

$$\lambda = \beta\Big(\frac{I_u}{1 + \alpha_1 I_u} + \frac{\eta I_e}{1 + \alpha_2 I_e}\Big),$$

and

$$\dot S = \Pi - (\mu + \lambda)S, \quad \dot E = \lambda S - k_1 E, \quad \dot I_u = \kappa E - k_2 I_u, \quad \dot I_e = \sigma I_u - k_3 I_e, \quad \dot R = \gamma_1 I_u + \gamma_2 I_e - \mu R,$$

with $k_1 = \mu + \kappa$, $k_2 = \mu + \sigma + \gamma_1 + \delta_1$, $k_3 = \mu + \gamma_2 + \delta_2$, on the positively invariant region $\mathcal D = \{S + E + I_u + I_e + R \le \Pi/\mu\}$, and

$$\mathcal R_0 = \frac{\beta \Pi \kappa (k_3 + \eta\sigma)}{\mu k_1 k_2 k_3}.$$

An endemic equilibrium is an equilibrium $\mathcal E_1 = (S^{**}, E^{**}, I_u^{**}, I_e^{**}, R^{**})$ of the system at which at least one of the infected components $E, I_u, I_e$ is nonzero.

**Lemma.** If $\mathcal R_0 > 1$, the system then has at least one endemic equilibrium in $\mathcal D$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $\mathcal R_0 > 1$, both $\beta > 0$ and $\kappa > 0$. At an equilibrium, $I_u = \kappa E/k_2$, $I_e = \sigma I_u/k_3 = \sigma\kappa E/(k_2 k_3)$, $S = \Pi/(\mu + \lambda)$ and $\lambda S = k_1 E$, where $\lambda = \lambda(E)$ is the force of infection at these values of $I_u, I_e$. An endemic equilibrium therefore corresponds to a root $E > 0$ of $g(E) = k_1$, where $g(E) = \Pi\lambda(E)/\big(E(\mu + \lambda(E))\big)$. As $E \to 0^+$, $g(E) \to \beta\Pi\kappa(k_3 + \eta\sigma)/(\mu k_2 k_3) = k_1\mathcal R_0 > k_1$, while $g(E) \le \Pi/E \to 0$ as $E \to \infty$. The function $g$ is continuous on $(0,\infty)$, so a root exists. Setting $R = (\gamma_1 I_u + \gamma_2 I_e)/\mu$ and summing the equilibrium equations gives $\mu(S + E + I_u + I_e + R) = \Pi - \delta_1 I_u - \delta_2 I_e \le \Pi$, so the equilibrium lies in $\mathcal D$.

The source derives the equilibrium from uniform persistence and places it in the interior of $\mathcal D$. That stronger conclusion needs further hypotheses, such as $\sigma > 0$, $\gamma_1 + \gamma_2 > 0$ and $\delta_1 + \delta_2 > 0$: for $\sigma = 0$, for instance, every equilibrium has $I_e = 0$.

## Sources

- M. A. Safi, S. M. Garba, "Global stability analysis of SEIR model with Holling type II incidence function", Computational and Mathematical Methods in Medicine 2012 (2012) 826052, Lemma 6, <https://doi.org/10.1155/2012/826052>, PMCID PMC3474276.
