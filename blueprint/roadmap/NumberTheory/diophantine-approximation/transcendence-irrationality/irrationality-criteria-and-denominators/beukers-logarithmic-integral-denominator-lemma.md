# Denominator lemma for Beukers's logarithmic double integral

For all integers $r, s \ge 0$, the improper double integral of $(-\log(xy)) x^r y^s / (1 - xy)$ over $(0, 1)^2$ converges and equals

$$
\int_0^1 \int_0^1 \frac{-\log(xy)}{1 - xy}\, x^r y^s\, dx\, dy =
\begin{cases}
2\left(\zeta(3) - \sum_{m=1}^{r} \dfrac{1}{m^3}\right) & \text{if } r = s, \\[10pt]
\dfrac{1}{|r - s|} \sum_{m = \min(r, s) + 1}^{\max(r, s)} \dfrac{1}{m^2} & \text{if } r \ne s.
\end{cases}
$$

In particular, whenever $r \ne s$, the integral is a positive rational number whose denominator divides $d_{\max(r, s)}^3$, where $d_N = \operatorname{lcm}\{1, 2, \dots, N\}$ (with $d_0 = 1$). At $r = s = 0$, the empty sum vanishes and the integral equals $2\zeta(3)$.

## Depends on

- [The zeta series at integers $k \ge 2$](../../../zeta-l-functions/riemann-zeta/irrationality-of-zeta-values/zeta-series-at-integers.md)

## Proof depends on

- [The zeta series at integers $k \ge 2$](../../../zeta-l-functions/riemann-zeta/irrationality-of-zeta-values/zeta-series-at-integers.md)

## Proof route

Write $-\log(xy) = (-\log x) + (-\log y)$ and expand $(1 - xy)^{-1} = \sum_{k=0}^{\infty} (xy)^k$ on $(0, 1)^2$. By Tonelli's theorem and $\int_0^1 t^m (-\log t)\,dt = (m + 1)^{-2}$, the integral equals $\sum_{k=0}^{\infty} \bigl(\frac{1}{(k+r+1)^2(k+s+1)} + \frac{1}{(k+r+1)(k+s+1)^2}\bigr)$. For $r = s$, this is $2\sum_{m=r+1}^{\infty} m^{-3} = 2(\zeta(3) - \sum_{m=1}^r m^{-3})$. For $r > s$, the algebraic identity $\frac{1}{a^2 b} + \frac{1}{a b^2} = \frac{1}{b - a}\bigl(\frac{1}{a^2} - \frac{1}{b^2}\bigr)$ with $a = k + s + 1$ and $b = k + r + 1$ telescopes the series to $\frac{1}{r - s}\sum_{m=s+1}^{r} \frac{1}{m^2}$. Since $|r - s| \mid d_{\max(r,s)}$ and $m^2 \mid d_{\max(r,s)}^2$ for every $m \le \max(r, s)$, multiplication by $d_{\max(r,s)}^3$ yields an integer.

## Sources

- F. Beukers, [*A note on the irrationality of $\zeta(2)$ and $\zeta(3)$*](https://doi.org/10.1112/blms/11.3.268), *Bulletin of the London Mathematical Society* 11 (1979), no. 3, pp. 268–272, Lemma 2.
