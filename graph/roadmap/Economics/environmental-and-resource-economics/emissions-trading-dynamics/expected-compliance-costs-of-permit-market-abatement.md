# Expected compliance costs of permit-market abatement

Let $W$ be a real Brownian motion adapted to a filtration $F$ on a probability space, with increments independent of the past. Fix $T > 0$, $r > 0$, $\varrho > 0$, $\Pi_0 \in \mathbb{R}$, $R_0 \in \mathbb{R}$ and $\tilde t \in [0, T)$. Let $\sigma : [0, T] \to \mathbb{R}$ be Borel measurable and bounded, with $\sigma = 0$ on $[\tilde t, T]$. Put $g(s) = e^{rT} - e^{rs}$. The integrand $\sigma_s/g(s)$, set to $0$ where $\sigma_s = 0$ and for $s > T$, is bounded and deterministic. Let $N_t = \int_0^t \sigma_s/g(s)\, dW_s$ be the Itô integral, taken in a continuous modification. As in [equilibrium abatement, trading and the permit price](equilibrium-abatement-trading-and-the-permit-price.md), let

$$
\alpha_t = r e^{rt}\Big(\frac{R_0}{e^{rT} - 1} + N_t\Big), \qquad \Pi_t = \Pi_0 e^{rt}, \qquad 0 \le t \le T.
$$

**Theorem.** The expected discounted abatement cost is

$$
\mathbb E\int_0^T e^{-rt}\big(\Pi_t\alpha_t + \varrho\alpha_t^2\big)\, dt = \Pi_0 R_0 + \frac{\varrho r R_0^2}{e^{rT} - 1} + \varrho r\int_0^T \frac{\sigma_s^2}{e^{rT} - e^{rs}}\, ds,
$$

and every term is finite.

**Proof.** Write $c = R_0/(e^{rT} - 1)$ and $v(t) = \int_0^t \sigma_s^2/g(s)^2\, ds$, which is at most $v(T) < \infty$. The integrand is progressive, deterministic and bounded.

- By [the Itô isometry for progressive integrands](../../../Probability/stochastic-calculus/it-integral/lintegral-ito-integral-sq-of-is-progress.md), $\mathbb E N_t^2 = v(t)$. In particular $N_0 = 0$ almost surely.
- By [the martingale property](../../../Probability/stochastic-calculus/it-integral/martingale-ito-integral-of-is-progressiv.md), $\mathbb E N_t = \mathbb E N_0 = 0$.
- The integrand is

    $$
    e^{-rt}\Pi_t\alpha_t + \varrho e^{-rt}\alpha_t^2 = \Pi_0 r e^{rt}(c + N_t) + \varrho r^2 e^{rt}(c + N_t)^2.
    $$

    It is jointly measurable, by continuity of the [continuous modification](../../../Probability/stochastic-calculus/it-integral/ito-integral-continuous-modification.md) of $N$. Its absolute value has expectation bounded uniformly in $t$ by a constant times $1 + v(T)$.

So Fubini's theorem allows taking the expectation inside, and

$$
\mathbb E\int_0^T(\dots)\, dt = \int_0^T\Big[\Pi_0 r e^{rt}c + \varrho r^2 e^{rt}\big(c^2 + v(t)\big)\Big]\, dt.
$$

Since $\int_0^T r e^{rt}\, dt = e^{rT} - 1$, the first two terms give $\Pi_0 R_0$ and $\varrho r R_0^2/(e^{rT} - 1)$. For the last term, Tonelli's theorem for the nonnegative integrand gives

$$
\varrho r^2\int_0^T e^{rt}v(t)\, dt = \varrho r^2\int_0^T\frac{\sigma_s^2}{g(s)^2}\int_s^T e^{rt}\, dt\, ds = \varrho r\int_0^T\frac{\sigma_s^2}{g(s)}\, ds.
$$

This is the source's Corollary 3, the expected aggregate compliance costs (4) for identical firms, where $d\langle\mathbb E_\cdot[Y(0,T)]\rangle_t = \sigma_t^2\, dt$. The source's (2) writes aggregate abatement with $N$ as the stochastic integral above. On this page that representation is a hypothesis.

## Depends on

- [Equilibrium abatement, trading and the permit price](equilibrium-abatement-trading-and-the-permit-price.md)

## Proof depends on

- [Itô isometry for progressive integrands](../../../Probability/stochastic-calculus/it-integral/lintegral-ito-integral-sq-of-is-progress.md)
- [Martingale property for progressive integrands](../../../Probability/stochastic-calculus/it-integral/martingale-ito-integral-of-is-progressiv.md)
- [Continuous modification of the Itô integral](../../../Probability/stochastic-calculus/it-integral/ito-integral-continuous-modification.md)

## Sources

- S. Kollenberg and L. Taschini, "Emissions trading systems with cap adjustments", *Journal of Environmental Economics and Management* 80:20–36, 2016, <https://doi.org/10.1016/j.jeem.2016.09.003>; accepted manuscript (LSE Research Online): Section 2.4, equation (4), PDF pp. 12–13; Appendix A.1, Corollary 3 and its proof, PDF pp. 24–25.
