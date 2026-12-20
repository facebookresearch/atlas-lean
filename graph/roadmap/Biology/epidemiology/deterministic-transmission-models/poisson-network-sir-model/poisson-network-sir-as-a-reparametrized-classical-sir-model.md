# Poisson network SIR as a reparametrized classical SIR model

**Setting.** An SIR epidemic spreads on a configuration-model random graph on $n$ nodes with Poisson degree distribution of mean $\mu$, per-edge transmission rate $\beta$ and recovery rate $\gamma$. The Poisson network SIR model with $S(0) = 1$, $I(0) = \rho$ is

$$\dot S = -\tilde\beta\,S\big(1 + \rho - S + \tilde{\mathcal R}^{-1}\log S\big), \qquad \dot I = -\dot S - \gamma I, \qquad R = 1 + \rho - S - I,$$

with $\tilde\beta = \mu\beta$, $\tilde\gamma = \beta + \gamma$ and the network reproduction number $\tilde{\mathcal R} = \tilde\beta/\tilde\gamma = \mu\beta/(\beta + \gamma)$.

For $b, c > 0$, the classical SIR model $\dot S = -bSI$, $\dot I = bSI - cI$, $\dot R = cI$ with $S(0) = 1$, $I(0) = d$, $R(0) = 0$ satisfies

$$\dot S = -b\,S\big(1 + d - S + \mathcal{R}_0^{-1}\log S\big), \qquad \dot I = -\dot S - cI, \qquad \mathcal{R}_0 = b/c .$$

**Proposition.** Let $b, c, \beta, \gamma > 0$ and $\mu > 0$. The epidemic-curve equations (hence the $S$-curves) of the Poisson network model and of the classical SIR model coincide iff $b = \tilde\beta$, $d = \rho$ and $c = \tilde\gamma$; then $\mathcal R_0 = \tilde{\mathcal R} < \mu$, and the network model's infection curve satisfies

$$\dot I = -\dot S - c\Big(1 - \frac{\mathcal R_0}{\mu}\Big)I.$$

## Remarks

The source's claims beyond the statement above. Section II.B, p. 5: "and consequently implies that $\mu = \Psi'(1) = \Psi''(1)/\mu = \mu_{ex}$, so that $\kappa = 1$ (see also Theorem 1)." Theorem 1 [Exact pairwise closure], p. 4: "The system (3) may be closed exactly by setting $[ASI] \simeq \kappa \frac{[AS][SI]}{[S]}$ for $A \in \{S, I\}$ iff the degree distribution $p$ is binomial, Poisson or negative binomial. The closure is exact in the sense that the equality in (1) with both sides multiplied by $n^{-1}$ holds asymptotically as $n \to \infty$." Section II.B, p. 5, after Proposition 1: "The result above indicates that the Poisson network SIR model will closely approximate the classical SIR model in terms of its Susceptible-Infected-Recovered (SIR) curves when the mean degree of the Poisson network ($\mu$) is high. In this scenario, the factor $1 - R_0/\mu$ approaches one." and "The lowest curve corresponds to $\mu = \infty$ which is the classical SIR model represented by ODEs (1) and (2)."

## Sources

- J. K. Wairimu, A. Gothard and G. A. Rempała, "Poisson Network SIR Epidemic Model", *Afrika Matematika* 36(3) (2025), 119, Theorem 1 and Proposition 1, <https://doi.org/10.1007/s13370-025-01339-0> (preprint arXiv:2501.00187).
