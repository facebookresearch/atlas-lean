# Beverton–Holt attenuation for oppositely ordered growth and capacity

Let $p \ge 2$ be an integer. For integers $t \ge 0$, let $\mu_t > 1$ and $K_t > 0$ be real with $\mu_{t+p}=\mu_t$ and $K_{t+p}=K_t$. Assume that $K_0,\ldots,K_{p-1}$ are not all equal and that one of the following holds:

- $\mu_0 \le \cdots \le \mu_{p-1}$ and $K_0 \ge \cdots \ge K_{p-1}$;
- $\mu_0 \ge \cdots \ge \mu_{p-1}$ and $K_0 \le \cdots \le K_{p-1}$.

Then the positive $p$-periodic solution of

$$
\bar x_{t+1}=\frac{\mu_t K_t \bar x_t}{K_t+(\mu_t-1)\bar x_t}
$$

has mean strictly below the mean carrying capacity:

$$
\frac{1}{p}\sum_{t=0}^{p-1}\bar x_t < \frac{1}{p}\sum_{t=0}^{p-1} K_t.
$$

## Depends on

- [Beverton–Holt map](../beverton-holt.md)

## Proof depends on

- [Beverton–Holt attractor with periodic growth and carrying capacity](beverton-holt-periodic-growth-attractor.md)

## Sources

- Y. Yang and R. J. Sacker, [*Resonance and attenuation in the n-periodic Beverton–Holt equation*](https://dornsife.usc.edu/robert-sacker/wp-content/uploads/sites/256/2023/06/Yang-Sacker-BH.pdf), Journal of Difference Equations and Applications 19 (2013), 1174–1191, §2, equation (4), the definition of attenuation and Theorem 2.2 (p. 1176), with the proof in §3 (pp. 1180–1184).
