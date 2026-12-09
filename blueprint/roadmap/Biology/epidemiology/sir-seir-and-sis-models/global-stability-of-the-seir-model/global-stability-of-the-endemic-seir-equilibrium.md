# Global stability of the endemic SEIR equilibrium

This page concerns the SEIR model with Holling type II (saturated) incidence and an educated (counselled) infected class, in the case where educated infected individuals do not transmit. It asks whether the endemic equilibrium attracts every solution that starts in the interior of the invariant region.

Let $S, E, I_u, I_e, R \ge 0$ be susceptible, exposed, uneducated infected, educated (counselled) infected and recovered individuals, with recruitment $\Pi > 0$, natural death $\mu > 0$, progression rate $\kappa$, education rate $\sigma$, recovery rates $\gamma_1, \gamma_2$, disease-induced death rates $\delta_1, \delta_2$, transmission rate $\beta$, saturation constants $\alpha_1, \alpha_2 \ge 0$ and relative infectiousness $\eta \in [0,1)$ of educated infected. The Holling type II force of infection is

$$\lambda = \beta\Big(\frac{I_u}{1 + \alpha_1 I_u} + \frac{\eta I_e}{1 + \alpha_2 I_e}\Big),$$

and

$$\dot S = \Pi - (\mu + \lambda)S, \quad \dot E = \lambda S - k_1 E, \quad \dot I_u = \kappa E - k_2 I_u, \quad \dot I_e = \sigma I_u - k_3 I_e, \quad \dot R = \gamma_1 I_u + \gamma_2 I_e - \mu R,$$

with $k_1 = \mu + \kappa$, $k_2 = \mu + \sigma + \gamma_1 + \delta_1$, $k_3 = \mu + \gamma_2 + \delta_2$, on the positively invariant region $\mathcal D = \{S + E + I_u + I_e + R \le \Pi/\mu\}$. The basic reproduction number of the system is

$$\mathcal R_0 = \frac{\beta \Pi \kappa (k_3 + \eta\sigma)}{\mu k_1 k_2 k_3},$$

and $\mathcal R_0^r$ denotes its value at $\eta = 0$, namely $\mathcal R_0^r = \beta\Pi\kappa/(\mu k_1 k_2)$. An endemic equilibrium is an equilibrium $(S^{**}, E^{**}, I_u^{**}, I_e^{**}, R^{**})$ of the system at which at least one of the infected components $E, I_u, I_e$ is nonzero.

**Theorem.** If educated infected do not transmit ($\eta = 0$), then $\mathcal R_0^r = \beta\Pi\kappa/(\mu k_1 k_2)$ and for $\mathcal R_0^r > 1$ the endemic equilibrium is unique and globally asymptotically stable in the interior of $\mathcal D$.

## Depends on

None.

## Proof depends on

- [LaSalle's invariance principle](../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)
- [Existence of an endemic SEIR equilibrium](existence-of-an-endemic-seir-equilibrium.md)

## Expansion

Write $f(I) = I/(1 + \alpha_1 I)$ and use the Volterra-type function

$$\mathcal F = S - S^{**}\ln S + E - E^{**}\ln E + \frac{k_1}{\kappa}\big(I_u - I_u^{**}\ln I_u\big).$$

After substituting the equilibrium relations, $\dot{\mathcal F}$ splits into three parts. The first is $\mu S^{**}(2 - S^{**}/S - S/S^{**}) \le 0$. The second is a cyclic term $\beta S^{**}f(I_u^{**})\,(4 - \cdots)$, which is non-positive by the arithmetic–geometric mean inequality. The third is a remainder that is non-positive because $f$ is increasing and $f(I)/I$ is non-increasing (concave incidence). The educated class $I_e$ is downstream and doesn't feed back when $\eta = 0$, so it converges once $I_u$ does.

## Sources

- M. A. Safi, S. M. Garba, "Global stability analysis of SEIR model with Holling type II incidence function", Computational and Mathematical Methods in Medicine 2012 (2012) 826052, Theorem 7, <https://doi.org/10.1155/2012/826052>, PMCID PMC3474276.
