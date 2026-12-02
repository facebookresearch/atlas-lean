# Effects of lower trade costs in the two-quality trade equilibrium

In the setting of the [trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md), with $0 < L < H$ and Assumption 1 of the model, consider shipping costs $(t_L, t_H)$ and $(t'_L, t'_H)$ with $t'_L \le t_L$, $t'_H \le t_H$ and $(t'_L, t'_H) \ne (t_L, t_H)$: a *reduction in trade costs*. For each country $k$ let $\tilde n^k_q$ and $\tilde n'^k_q$ be the positive solutions of the country-$k$ equations before and after (the effective numbers of firms of the trade equilibrium, when it exists), and let

$$v^k(y) = (\tilde n^k_H)^{\theta_H}\phi_H(y) + (\tilde n^k_L)^{\theta_L}\phi_L(y), \qquad v'^k(y) = (\tilde n'^k_H)^{\theta_H}\phi_H(y) + (\tilde n'^k_L)^{\theta_L}\phi_L(y),$$

the index with which, in the source, the average welfare of consumers with income $y$ in country $k$ increases.

**Theorem.** In each country $k$:

1. If only $t_H$ falls ($t'_L = t_L$, $t'_H < t_H$), then $\tilde n'^k_H > \tilde n^k_H$ and $\tilde n'^k_L < \tilde n^k_L$. If only $t_L$ falls, then $\tilde n'^k_L > \tilde n^k_L$ and $\tilde n'^k_H < \tilde n^k_H$.
2. For every reduction in trade costs, the set of incomes $y$ with $v'^k(y) > v^k(y)$ has positive probability under $G^k$.

**Proof.** Fix $k$ and drop it from the notation; write $\lambda_q = e^{-t_qq/\theta_q}$, $\lambda'_q = e^{-t'_qq/\theta_q}$, $x'_q = x_q/(1 + \lambda_q)$ and $x''_q = x_q/(1 + \lambda'_q)$. A lower $t_q$ gives a higher $\lambda_q$ and a lower break-even level, so $x''_q \le x'_q$, with equality exactly when $t'_q = t_q$. The country's equations before and after are those of the [unique autarky equilibrium](unique-autarky-equilibrium-with-two-qualities.md) with break-even levels $x'_q$ and $x''_q$.

(1) As in the proof of that theorem, with break-even levels $z_L, z_H$ the positive solution is $\tilde n_L = tN/z_L$, $\tilde n_H = (1 - t)N/z_H$, where $t \in (0, 1)$ is the unique zero of $h(t) = \mathbb E[r(y; t)] - t$ with

$$r(y; t) = \frac{1}{1 + \beta(t)\,\phi_H(y)/\phi_L(y)}, \qquad \beta(t) = \frac{\bigl((1 - t)N/z_H\bigr)^{\theta_H}}{\bigl(tN/z_L\bigr)^{\theta_L}};$$

$h$ is continuous, positive near $0$ and negative near $1$, so by the intermediate value theorem it is positive before its zero and negative after it. If $z_H$ decreases with $z_L$ fixed, $\beta(t)$ increases for every $t$, so $r(y; t)$ decreases for every $y$, the new function $h$ lies strictly below the old one (the expectation of a positive difference is positive), and the old zero $t^*$ satisfies $h_{\text{new}}(t^*) < 0$; hence the new zero $t^{**}$ is smaller. Then $\tilde n_L = tN/z_L$ falls and $\tilde n_H = (1 - t)N/z_H$ rises, since both factors rise. This is the case $t'_H < t_H$, $t'_L = t_L$. If instead $z_L$ decreases with $z_H$ fixed, $\beta(t)$ decreases, $h$ moves strictly up, $h_{\text{new}}(t^*) > 0$, and the new zero is larger; then $\tilde n_H = (1 - t)N/z_H$ falls and $\tilde n_L = tN/z_L$ rises. This is the case $t'_L < t_L$, $t'_H = t_H$.

(2) Suppose instead that $v'(y) \le v(y)$ for $G^k$-almost every $y$. If $\tilde n'_L > \tilde n_L$ and $\tilde n'_H > \tilde n_H$, then $v' > v$ everywhere, which is impossible since $G^k$ is a probability measure; so $\tilde n'_q \le \tilde n_q$ for some $q$, and since $\theta_q < 1$, $(\tilde n'_q)^{\theta_q - 1} \ge \tilde n_q^{\theta_q - 1}$. The equation for $q$ before and after then gives

$$x''_q = N\,\mathbb E\Bigl[\frac{(\tilde n'_q)^{\theta_q - 1}\phi_q(y)}{v'(y)}\Bigr] \ge N\,\mathbb E\Bigl[\frac{\tilde n_q^{\theta_q - 1}\phi_q(y)}{v(y)}\Bigr] = x'_q \ge x''_q,$$

so equality holds throughout: $t'_q = t_q$, and the nonnegative integrand difference has expectation $0$. That difference is positive at every $y$ if $\tilde n'_q < \tilde n_q$, so $\tilde n'_q = \tilde n_q$, and then $v' = v$ almost surely, in particular at some $y$. For the other quality $q'$,

$$v' - v = \bigl((\tilde n'_{q'})^{\theta_{q'}} - \tilde n_{q'}^{\theta_{q'}}\bigr)\phi_{q'}$$

with $\phi_{q'} > 0$, so $\tilde n'_{q'} = \tilde n_{q'}$ too. Since $(t'_L, t'_H) \ne (t_L, t_H)$ and $t'_q = t_q$, we have $t'_{q'} < t_{q'}$, so $x''_{q'} < x'_{q'}$; but the equation for $q'$ has the same right-hand side before and after, because the effective numbers are unchanged. This contradiction proves (2).

## Depends on

- [Trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md)

## Proof depends on

- [Unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section IV, the welfare index $v^k(y)$ and (17) on p. 741, Proposition 3 with footnotes 24–25 on p. 742, and the effect of a fall in $t_H$ on p. 740. The source argues part 1 by comparative statics and part 2 by the contradiction of footnote 24 for a fall in $t_H$, extended to other reductions in footnote 25; the page proves both for discrete reductions. Proposition 3's last sentence (the highest- or lowest-income groups *may* lose) is a possibility claim and is not stated here. Formulas read from rendered page images of the published (University of Chicago Press typeset, not JSTOR) copy. (Read in the published version.)
