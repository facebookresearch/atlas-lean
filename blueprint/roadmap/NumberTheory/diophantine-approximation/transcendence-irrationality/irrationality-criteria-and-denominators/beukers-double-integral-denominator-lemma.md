# Denominator lemma for Beukers's double integral

For all integers $r, s \ge 0$, the function $x^r y^s / (1 - xy)$ is Lebesgue integrable over $(0, 1)^2$. The improper double integral converges as its two upper endpoints independently approach $1$ from below, its limit equals the iterated Lebesgue integral over $(0, 1)^2$, and it equals

$$
\int_0^1 \int_0^1 \frac{x^r y^s}{1 - xy}\, dx\, dy =
\begin{cases}
\zeta(2) - \sum_{m=1}^{r} \dfrac{1}{m^2} & \text{if } r = s, \\[8pt]
\dfrac{1}{|r - s|} \sum_{m = \min(r, s) + 1}^{\max(r, s)} \dfrac{1}{m} & \text{if } r \ne s.
\end{cases}
$$

Here $\zeta(2)$ denotes $\operatorname{Re}(\mathrm{riemannZeta}(2))$.

In particular, whenever $r \ne s$, the integral is a positive rational number whose denominator divides $d_{\max(r, s)}^2$, where $d_N = \operatorname{lcm}\{1, 2, \dots, N\}$ (with $d_0 = 1$). When $r = s = 0$, the empty sum is $0$ and the integral equals $\zeta(2)$.

## Expansion

Statement prerequisites:

- [The zeta series at integers $k \ge 2$](../../../zeta-l-functions/riemann-zeta/irrationality-of-zeta-values/zeta-series-at-integers.md)

Proof prerequisites:

- [The zeta series at integers $k \ge 2$](../../../zeta-l-functions/riemann-zeta/irrationality-of-zeta-values/zeta-series-at-integers.md)

## Sources

- F. Beukers, [*A note on the irrationality of $\zeta(2)$ and $\zeta(3)$*](https://doi.org/10.1112/blms/11.3.268), *Bulletin of the London Mathematical Society* 11 (1979), no. 3, pp. 268–272, Lemma 1.
