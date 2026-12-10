# Stochastic exponential driven by a one-dimensional diffusion

Let $J = (l, r)$ with $-\infty \le l < r \le \infty$, and let $\mu, \sigma : J \to \mathbb R$ be Borel functions satisfying the *Engelbert–Schmidt conditions* $\sigma(x) \ne 0$ for all $x \in J$ and $1/\sigma^2, \mu/\sigma^2 \in L^1_{\mathrm{loc}}(J)$. Let $Y$ be the solution, unique in law, of $dY_t = \mu(Y_t)\,dt + \sigma(Y_t)\,dW_t$, $Y_0 = x_0 \in J$, with exit time $\zeta$ from $J$, absorbed after $\zeta$ at the endpoint where it exits. $Y$ *exits at $r$* if $P(\zeta < \infty, \lim_{t \uparrow \zeta} Y_t = r) > 0$, and *exits at $l$* if $P(\zeta < \infty, \lim_{t \uparrow \zeta} Y_t = l) > 0$.

- For a Borel $b : J \to \mathbb R$ with $b^2/\sigma^2 \in L^1_{\mathrm{loc}}(J)$, the *stochastic exponential* is

    $$Z_t = \exp\Big(\int_0^{t \wedge \zeta} b(Y_u)\,dW_u - \frac12\int_0^{t \wedge \zeta} b^2(Y_u)\,du\Big),$$

    with $Z_t = 0$ for $t \ge \zeta$ on $\{\zeta < \infty, \int_0^\zeta b^2(Y_u)\,du = \infty\}$; it is a nonnegative continuous local martingale.

- The *auxiliary diffusion* $\tilde Y$, with $\tilde Y_0 = x_0$ and the same exit conventions, solves

    $$d\tilde Y_t = (\mu + b\sigma)(\tilde Y_t)\,dt + \sigma(\tilde Y_t)\,d\tilde W_t.$$

- For a fixed $c \in J$, set $\rho(x) = \exp(-\int_c^x 2\mu/\sigma^2)$, $\tilde\rho(x) = \rho(x)\exp(-\int_c^x 2b/\sigma)$, $s(x) = \int_c^x \rho$ and $\tilde s(x) = \int_c^x \tilde\rho$, extended to the endpoints by monotone limits.
- The endpoint $r$ is *good* if $s(r) < \infty$ and $(s(r) - s)b^2/(\rho\sigma^2)$ is integrable on $(x, r)$ for some $x \in J$; the endpoint $l$ is *good* if $s(l) > -\infty$ and $(s - s(l))b^2/(\rho\sigma^2)$ is integrable on $(l, x)$ for some $x \in J$. An endpoint that is not good is *bad*.

## Sources

- A. Mijatović and M. Urusov, "On the martingale property of certain local martingales", *Probability Theory and Related Fields* 152(1–2):1–30, 2012, <https://doi.org/10.1007/s00440-010-0314-7>, read from arXiv:0905.3701v3, whose arXiv comment states that it is to appear in the journal: Section 2, (4)–(8), (15)–(19), (24) and (26), and the definitions of exiting at an endpoint and of good and bad endpoints.
