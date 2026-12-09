# Denominator lemma for Beukers's double integral

For all integers $r, s \ge 0$, the improper double integral of $x^r y^s / (1 - xy)$ over $(0, 1)^2$ converges and equals

$$
\int_0^1 \int_0^1 \frac{x^r y^s}{1 - xy}\, dx\, dy =
\begin{cases}
\zeta(2) - \sum_{m=1}^{r} \dfrac{1}{m^2} & \text{if } r = s, \\[8pt]
\dfrac{1}{|r - s|} \sum_{m = \min(r, s) + 1}^{\max(r, s)} \dfrac{1}{m} & \text{if } r \ne s.
\end{cases}
$$

In particular, whenever $r \ne s$, the integral is a positive rational number whose denominator divides $d_{\max(r, s)}^2$, where $d_N = \operatorname{lcm}\{1, 2, \dots, N\}$ (with $d_0 = 1$). When $r = s = 0$, the empty sum is $0$ and the integral equals $\zeta(2)$.

## Depends on

- [The zeta series at integers $k \ge 2$](../../../zeta-l-functions/riemann-zeta/irrationality-of-zeta-values/zeta-series-at-integers.md)

## Proof depends on

- [The zeta series at integers $k \ge 2$](../../../zeta-l-functions/riemann-zeta/irrationality-of-zeta-values/zeta-series-at-integers.md)

## Proof route

Expand $(1 - xy)^{-1} = \sum_{k=0}^{\infty} (xy)^k$ on $(0, 1)^2$ and apply Tonelli's theorem to the nonnegative terms to get $\sum_{k=0}^{\infty} \frac{1}{(k + r + 1)(k + s + 1)}$. When $r = s$, shifting indices yields $\sum_{m=r+1}^{\infty} m^{-2} = \zeta(2) - \sum_{m=1}^{r} m^{-2}$. When $r > s$ (and symmetrically for $s > r$), partial fractions write $\frac{1}{(k+r+1)(k+s+1)} = \frac{1}{r-s}\bigl(\frac{1}{k+s+1} - \frac{1}{k+r+1}\bigr)$, which telescopes to $\frac{1}{r-s}\sum_{m=s+1}^{r} \frac{1}{m}$. Both $|r-s|$ and every $m \in \{\min(r,s)+1, \dots, \max(r,s)\}$ lie in $\{1, \dots, \max(r,s)\}$ and therefore divide $d_{\max(r,s)}$, so $d_{\max(r,s)}^2$ clears all denominators.

## Sources

- F. Beukers, [*A note on the irrationality of $\zeta(2)$ and $\zeta(3)$*](https://doi.org/10.1112/blms/11.3.268), *Bulletin of the London Mathematical Society* 11 (1979), no. 3, pp. 268–272, Lemma 1.
