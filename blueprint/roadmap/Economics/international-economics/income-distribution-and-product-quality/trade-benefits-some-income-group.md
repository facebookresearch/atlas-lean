# Trade with incomplete specialization benefits some income group

In the setting of the [trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md), with $0 < L < H$ and shipping costs $t_L, t_H > 0$, fix a country $k$. Let $(n_L, n_H)$ be the [autarky equilibrium with both segments active](unique-autarky-equilibrium-with-two-qualities.md) of country $k$ (population $N^k$, income distribution $G^k$, break-even sales $x_q$), let $(\tilde n_L, \tilde n_H)$ be the positive solution of the country-$k$ equations with break-even sales $x_q/(1 + \lambda_q)$ (the effective numbers of firms of the trade equilibrium, when it exists), and let

$$v(y) = n_H^{\theta_H}\phi_H(y) + n_L^{\theta_L}\phi_L(y), \qquad \tilde v(y) = \tilde n_H^{\theta_H}\phi_H(y) + \tilde n_L^{\theta_L}\phi_L(y),$$

the autarky and trade values of the index with which, in the source, the average welfare of consumers with income $y$ in country $k$ increases.

**Theorem.**

1. The set of incomes $y$ with $\tilde v(y) > v(y)$ has positive probability under $G^k$.
2. If $\tilde n_L > n_L$ and $\tilde n_H > n_H$, then $\tilde v(y) > v(y)$ for every income $y$.

**Proof.** (2) Each term of $\tilde v$ exceeds the corresponding term of $v$, since $\theta_q > 0$ and $\phi_q > 0$.

(1) Suppose instead that $\tilde v \le v$ holds $G^k$-almost surely. By (2) and since a probability measure gives the whole line measure $1$, it is not the case that $\tilde n_L > n_L$ and $\tilde n_H > n_H$; so $\tilde n_q \le n_q$ for some $q$, and since $\theta_q < 1$, $\tilde n_q^{\theta_q - 1} \ge n_q^{\theta_q - 1}$. The country-$k$ equation for $q$ in trade and in autarky then gives

$$\frac{x_q}{1 + \lambda_q} = N^k\,\mathbb E^k\Bigl[\frac{\tilde n_q^{\theta_q - 1}\phi_q(y)}{\tilde v(y)}\Bigr] \ge N^k\,\mathbb E^k\Bigl[\frac{n_q^{\theta_q - 1}\phi_q(y)}{v(y)}\Bigr] = x_q,$$

which is impossible because $\lambda_q = e^{-t_qq/\theta_q} > 0$ and $x_q > 0$.

## Depends on

- [Trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md)
- [Unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md)

## Proof depends on

No page: the proof compares the two market-clearing equations, as shown above.

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section IV, p. 742 (the autarky equilibrium is the solution of (15) with $\lambda_H = \lambda_L = 0$; "If the effective number of brands at both quality levels rises as a result of trade, then all consumers must gain"; "Although trade may not benefit every income group, it always benefits some such groups"), footnote 25 (the proof follows footnote 24), the welfare index $v^k(y)$ on p. 741 and (12) on p. 734. The page states the comparison for the index, not for welfare itself, and reads "some income group" as a set of incomes of positive probability. Read in the published version.
