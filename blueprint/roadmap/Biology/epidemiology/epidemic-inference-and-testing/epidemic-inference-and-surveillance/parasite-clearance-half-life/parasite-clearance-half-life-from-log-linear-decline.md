# Parasite clearance half-life from log-linear decline

Let $P(t) > 0$ be the parasite density of a treated patient at time $t$ after the start of treatment, and suppose that after a lag phase ending at $t_{\mathrm{lag}} \ge 0$ the density declines log-linearly,

$$\log_e P(t) \;=\; c - k\,(t - t_{\mathrm{lag}}), \qquad t \ge t_{\mathrm{lag}},$$

with clearance rate constant $k > 0$. Then the parasite clearance half-life, the time for the density to halve during the log-linear phase, is

$$t_{1/2} \;=\; \frac{\log 2}{k},$$

independently of the starting density and of $t_{\mathrm{lag}}$: for all $t, t' \ge t_{\mathrm{lag}}$, $P(t') = P(t)/2$ exactly when $t' = t + t_{1/2}$. If the half-lives of a population have a law $\nu$ on $\mathbb{R}$ whose image under $\log$ is the normal law with mean $\mu$ and some variance $v \ge 0$ ($v = 0$, a point mass, included), the geometric mean half-life $\exp \int \log t_{1/2}\, d\nu$ is $e^{\mu}$; here $\log$ is extended to all of $\mathbb{R}$ by $\log x = \log|x|$ and $\log 0 = 0$, so $\nu$ need not live on the positive reals.

## Expansion

From the log-linear law, $P(t + t_{1/2})/P(t) = e^{-k t_{1/2}} = 1/2$ gives $t_{1/2} = \log 2/k$, the same relation as for first-order drug elimination. If $\log t_{1/2}$ has mean $\mu$, then $\exp \int \log t_{1/2}\, d\nu = e^{\mu}$ by definition of the mean.

Statement prerequisites:

- [Half-life in terms of clearance and volume](../../../../pharmacokinetics/one-compartment-linear-pharmacokinetics/half-life-elim-rate.md)

## Sources

- A. P. Phyo, S. Nkhoma, K. Stepniewska, E. A. Ashley, S. Nair, R. McGready, et al., "Emergence of artemisinin-resistant malaria on the western border of Thailand: a longitudinal study", *The Lancet* 379(9830) (2012) 1960–1966, Methods, "Statistical analysis", <https://doi.org/10.1016/S0140-6736(12)60484-X> (PMC3525980).
