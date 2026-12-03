# Inverse Black–Scholes function near price one

For real $k$ and $(1 - e^{k})^{+} \le c < 1$, let $\mathrm{IBS}(k, c)$ be the [implied total variance](../implied-total-variance/implied-total-variance.md)
of the normalized call price $c$ at log-moneyness $k$, so that $\mathrm{BS}(k, \mathrm{IBS}(k, c)) = c$. Define
$\varepsilon_2(k, c)$ by

$$
\mathrm{IBS}(k, c) = -8\log(1 - c) - 4\log\bigl(-\log(1 - c)\bigr) + 4k - 4\log\pi + \varepsilon_2(k, c)
$$

whenever $(1 - e^{k})^{+} \le c < 1$ and $0 < 1 - c < 1$. Then for every $\kappa > 0$,

$$
\lim_{c \uparrow 1}\ \sup_{k \in [-\kappa, \kappa]} |\varepsilon_2(k, c)| = 0 .
$$

(For $|k| \le \kappa$ the definition applies once $c \ge 1 - e^{-\kappa}$, since then $c \ge (1 - e^{k})^{+}$.)

## Depends on

- [Implied total variance](../implied-total-variance/implied-total-variance.md)

## Proof depends on

None in ATLAS. The source proof (Lemmas 3.1 and 3.2) uses only the Mills-ratio bound $|xU(x) - 1| \le 1/x^2$, proved inline in the source, and the monotonicity recorded on the implied total variance page.

## Sources

- M. R. Tehranchi, "Asymptotics of implied volatility far from maturity", *Journal of Applied Probability* 46(3):629–650, 2009, <https://doi.org/10.1239/jap/1253279843>, Lemma 3.2 and its proof, which uses Lemma 3.1: $\log(1 - \mathrm{BS}(k, v))$ equals

    $$
    -v/8 - \tfrac12\log v + k/2 + \tfrac12\log(8/\pi) + \varepsilon_1(k, v)
    $$

    with $\varepsilon_1 \to 0$ as $v \to \infty$ uniformly for $k \in [-\kappa, \kappa]$, proved from the bound $|xU(x) - 1| \le 1/x^{2}$ on Mills' ratio $U$.
