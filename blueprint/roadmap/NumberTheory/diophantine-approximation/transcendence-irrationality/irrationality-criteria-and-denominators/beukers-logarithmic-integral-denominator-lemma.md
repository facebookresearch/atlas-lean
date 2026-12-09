# Denominator lemma for Beukers's logarithmic double integral

For all integers `$r, s \ge 0$`, the improper double integral of `$(-\log(xy)) x^r y^s / (1 - xy)$` over `$(0, 1)^2$` converges and equals

$$
\int_0^1 \int_0^1 \frac{-\log(xy)}{1 - xy}\, x^r y^s\, dx\, dy =
\begin{cases}
2\left(\zeta(3) - \sum_{m=1}^{r} \dfrac{1}{m^3}\right) & \text{if } r = s, \\[10pt]
\dfrac{1}{|r - s|} \sum_{m = \min(r, s) + 1}^{\max(r, s)} \dfrac{1}{m^2} & \text{if } r \ne s.
\end{cases}
$$

In particular, whenever `$r \ne s$`, the integral is a positive rational number whose denominator in lowest terms divides `$d_{\max(r, s)}^3$`, where `$d_N = \operatorname{lcm}\{1, 2, \dots, N\}$` (with `$d_0 = 1$`). At `$r = s = 0$`, the empty sum vanishes and the integral equals `$2\zeta(3)$`.

## Expansion

Statement prerequisites:

- [The zeta series at integers $k \ge 2$](../../../zeta-l-functions/riemann-zeta/irrationality-of-zeta-values/zeta-series-at-integers.md)

Proof prerequisites:

- [The zeta series at integers $k \ge 2$](../../../zeta-l-functions/riemann-zeta/irrationality-of-zeta-values/zeta-series-at-integers.md)

## Sources

- F. Beukers, [*A note on the irrationality of $\zeta(2)$ and $\zeta(3)$*](https://doi.org/10.1112/blms/11.3.268), *Bulletin of the London Mathematical Society* 11 (1979), no. 3, pp. 268–272, Lemma 2.
