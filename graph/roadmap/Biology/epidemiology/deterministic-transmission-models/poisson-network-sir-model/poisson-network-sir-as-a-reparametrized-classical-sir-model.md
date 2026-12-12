# Poisson network SIR as a reparametrized classical SIR model

**Setting.** An SIR epidemic spreads on a configuration-model random graph on $n$ nodes with Poisson degree distribution of mean $\mu$, per-edge transmission rate $\beta$ and recovery rate $\gamma$. The Poisson network SIR model with $S(0) = 1$, $I(0) = \rho$ is

$$\dot S = -\tilde\beta\,S\big(1 + \rho - S + \tilde{\mathcal R}^{-1}\log S\big), \qquad \dot I = -\dot S - \gamma I, \qquad R = 1 + \rho - S - I,$$

with $\tilde\beta = \mu\beta$, $\tilde\gamma = \beta + \gamma$ and the network reproduction number $\tilde{\mathcal R} = \tilde\beta/\tilde\gamma = \mu\beta/(\beta + \gamma)$.

For $b, c > 0$, the classical SIR model $\dot S = -bSI$, $\dot I = bSI - cI$, $\dot R = cI$ with $S(0) = 1$, $I(0) = d$, $R(0) = 0$ satisfies

$$\dot S = -b\,S\big(1 + d - S + \mathcal{R}_0^{-1}\log S\big), \qquad \dot I = -\dot S - cI, \qquad \mathcal{R}_0 = b/c .$$

**Proposition.** Let $b, c, \beta, \gamma > 0$ and $\mu > 0$. The closed susceptible right-hand sides agree on $(0,1]$ iff $b = \tilde\beta$, $d = \rho$ and $c = \tilde\gamma$. Under these conditions the two $S$-curves coincide, $\mathcal R_0 = \tilde{\mathcal R} < \mu$, and the network model's infection curve satisfies

$$\dot I = -\dot S - c\Big(1 - \frac{\mathcal R_0}{\mu}\Big)I.$$

## Sources

- J. K. Wairimu, A. Gothard and G. A. Rempała, "Poisson Network SIR Epidemic Model", *Afrika Matematika* 36(3) (2025), 119, Theorem 1 and Proposition 1, <https://doi.org/10.1007/s13370-025-01339-0> (preprint arXiv:2501.00187).
