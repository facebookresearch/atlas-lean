# SEIR disease-free equilibrium is globally stable

This page concerns the SEIR model with Holling type II (saturated) incidence, in which infected individuals may be educated (counselled). It asks whether the disease dies out from every initial state in the invariant region when the basic reproduction number does not exceed one.

Let $S, E, I_u, I_e, R \ge 0$ be susceptible, exposed, uneducated infected, educated (counselled) infected and recovered individuals, with recruitment $\Pi > 0$, natural death $\mu > 0$, progression rate $\kappa$, education rate $\sigma$, recovery rates $\gamma_1, \gamma_2$, disease-induced death rates $\delta_1, \delta_2$, transmission rate $\beta$, saturation constants $\alpha_1, \alpha_2 \ge 0$ and relative infectiousness $\eta \in [0,1)$ of educated infected. The Holling type II force of infection is

$$\lambda = \beta\Big(\frac{I_u}{1 + \alpha_1 I_u} + \frac{\eta I_e}{1 + \alpha_2 I_e}\Big),$$

and

$$\dot S = \Pi - (\mu + \lambda)S, \quad \dot E = \lambda S - k_1 E, \quad \dot I_u = \kappa E - k_2 I_u, \quad \dot I_e = \sigma I_u - k_3 I_e, \quad \dot R = \gamma_1 I_u + \gamma_2 I_e - \mu R,$$

with $k_1 = \mu + \kappa$, $k_2 = \mu + \sigma + \gamma_1 + \delta_1$, $k_3 = \mu + \gamma_2 + \delta_2$, on the positively invariant region $\mathcal D = \{S + E + I_u + I_e + R \le \Pi/\mu\}$. The disease-free equilibrium is $\mathcal E_0 = (\Pi/\mu, 0,0,0,0)$ and

$$\mathcal R_0 = \frac{\beta \Pi \kappa (k_3 + \eta\sigma)}{\mu k_1 k_2 k_3}.$$

**Theorem.** $\mathcal E_0$ is globally asymptotically stable in $\mathcal D$ whenever $\mathcal R_0 \le 1$.

## Depends on

None.

## Proof depends on

- [LaSalle's invariance principle](../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Expansion

Saturation only lowers the incidence: $\lambda S \le \beta(\Pi/\mu)(I_u + \eta I_e)$ on $\mathcal D$. The linear function

$$\mathcal F = \frac{\kappa(k_3 + \eta\sigma)}{k_1 k_2}E + \frac{k_3 + \eta\sigma}{k_2} I_u + \eta I_e$$

then satisfies $\dot{\mathcal F} \le k_3(\mathcal R_0 - 1)(I_u + \eta I_e) \le 0$ (this scaling also covers $\eta = 0$), with equality only when the infected classes vanish. LaSalle's invariance principle then gives convergence to $\mathcal E_0$.

## Sources

- M. A. Safi, S. M. Garba, "Global stability analysis of SEIR model with Holling type II incidence function", Computational and Mathematical Methods in Medicine 2012 (2012) 826052, Theorem 4, <https://doi.org/10.1155/2012/826052>, PMCID PMC3474276.
