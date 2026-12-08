# A volatility-proportional risk premium on permits is a constant-drift change of measure

Let $W$ be a real Brownian motion under a probability measure $\mathbb P$, fix $T > 0$, $r > 0$ and $k \in \mathbb{R}$, and let $\sigma : [0, T] \to \mathbb{R}$ be of class $C^1$. In the permit market of [equilibrium abatement, trading and the permit price](equilibrium-abatement-trading-and-the-permit-price.md) with the source's responsive allocation mechanism, $\sigma_t = 2\varrho V_t(\delta, r)\kappa_t$, where $V_t(\delta, r) = (\delta + r)/(e^{(\delta + r)(T - t)} - 1)$, $\delta \ge 0$ is the adjustment rate, and $\kappa$ is the emissions volatility, which vanishes near $T$. Let $P$ be a positive continuous process with

$$
P_t = P_0 + \int_0^t (r + q_s)P_s\, ds + \int_0^t \sigma_s\, dW_s, \qquad q_s = \frac{k\,\sigma_s}{P_s},
$$

so that the risk premium $q$ is proportional to the volatility $\sigma/P$ of permit returns, with factor $k$.

**Theorem.**

1. Let $\mathbb Q$ have density $d\mathbb Q/d\mathbb P = \exp(-kW_T - k^2T/2)$. Under $\mathbb Q$, the process $W^{\mathbb Q}_t = W_t + kt$, $0 \le t \le T$, has the finite-dimensional laws of Brownian motion.
2. Almost surely, for every $t \in [0, T]$, $P_t = P_0 + \int_0^t rP_s\, ds + \int_0^t\sigma_s\, dW^{\mathbb Q}_s$. Here $\int_0^t\sigma\, dW^{\mathbb Q}$ is the pathwise integral $\sigma(t)W^{\mathbb Q}_t - \int_0^t\sigma'(s)W^{\mathbb Q}_s\, ds$, so under $\mathbb Q$ the price has drift $r$, the risk-neutral dynamics.

**Proof.** *Part 1* is [Girsanov's theorem for a constant drift](../../../Probability/stochastic-calculus/has-law-sub-drift-with-density.md) with $\mu = -k$: the density is $\exp(\mu W_T - \mu^2 T/2)$, and $W_t - \mu t = W_t + kt$.

*Part 2.* Since $q_sP_s = k\sigma_s$, the drift term is $\int_0^t rP_s\, ds + k\int_0^t\sigma_s\, ds$. By [Wiener's integration by parts](../../../Probability/stochastic-calculus/it-integral/ito-integral-deterministic-eq.md), almost surely $\int_0^t\sigma\, dW = \sigma(t)W_t - \int_0^t\sigma'(s)W_s\, ds$ for each $t$, using $W_0 = 0$. Both sides are continuous in $t$, so this holds for all $t$ simultaneously. Integration by parts also gives

$$
k\big(t\sigma(t) - \int_0^t s\sigma'(s)\, ds\big) = k\int_0^t\sigma_s\, ds.
$$

Adding the two identities gives

$$
\int_0^t\sigma\, dW + k\int_0^t\sigma\, ds = \sigma(t)W^{\mathbb Q}_t - \int_0^t\sigma'(s)W^{\mathbb Q}_s\, ds.
$$

This is the source's risk-premium specification (6) with the price returns (5), and the change of measure of its Appendix B. There the market price of risk $q_tP_t/(2\varrho V_t\kappa_t)$ is assumed constant, and the density $e^{-\vartheta_t + rt}$ reduces to the one in part 1. The source's normalization of $q$ to values in $[0, 1]$ and its numerical illustration are not used here.

## Depends on

- [Equilibrium abatement, trading and the permit price](equilibrium-abatement-trading-and-the-permit-price.md)

## Proof depends on

- [Girsanov's theorem for a constant drift](../../../Probability/stochastic-calculus/has-law-sub-drift-with-density.md)
- [Wiener's integration by parts](../../../Probability/stochastic-calculus/it-integral/ito-integral-deterministic-eq.md)

## Sources

- S. Kollenberg and L. Taschini, "Emissions trading systems with cap adjustments", *Journal of Environmental Economics and Management* 80:20–36, 2016, <https://doi.org/10.1016/j.jeem.2016.09.003>; accepted manuscript (LSE Research Online): Section 2.5, the price returns (5) and the risk premium (6) with $V_t(\delta, r)$, PDF pp. 14–16; Appendix B, equations (20)–(21) and the change of measure, PDF pp. 25–26.
