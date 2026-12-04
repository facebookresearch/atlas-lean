
# Estate taxes raise and bequest motives lower the tail exponent

1. Let $\alpha$ and $\alpha'$ both satisfy the hypotheses of [the tail exponent equation](the-tail-exponent-equation-has-a-unique-positive-root.md), with roots $\mu$ and $\mu'$. If $\alpha' \le \alpha$ almost surely and $\mathbb P(\alpha' < \alpha) > 0$, then $\mu' > \mu$.
2. In the [intergenerational wealth recursion with random returns](intergenerational-wealth-recursion-with-random-returns.md), with i.i.d. returns of a fixed distribution, raising the estate tax $b$ lowers $\alpha(r)$ strictly for every $r$, and raising the bequest weight $\chi$ raises it strictly. Consequently, when the hypotheses of the tail exponent equation hold at both parameter values, the tail exponent strictly increases with $b$ and strictly decreases with $\chi$: estate taxes make the tail of wealth thinner, and stronger bequest motives make it heavier.

## Depends on

- [The tail exponent equation has a unique positive root](the-tail-exponent-equation-has-a-unique-positive-root.md)
- [Intergenerational wealth recursion with random returns](intergenerational-wealth-recursion-with-random-returns.md)

## Proof depends on

- [The tail exponent equation has a unique positive root](the-tail-exponent-equation-has-a-unique-positive-root.md): the sign of $\mathbb E[\alpha'^s] - 1$ on either side of $\mu'$.

*Part 1.* Since $x \mapsto x^\mu$ is strictly increasing on $(0, \infty)$, $\alpha'^{\mu} \le \alpha^\mu$ almost surely, with strict inequality on an event of positive probability. Hence $\mathbb E[\alpha'^{\mu}] < \mathbb E[\alpha^\mu] = 1$. Since $\mathbb E[\alpha'^{s}] > 1$ for $s > \mu'$, and $\mu > 0$, this forces $\mu < \mu'$.

*Part 2.* In $\alpha(r) = e^{rT} / D$ with

$$D = \chi^{-1/\sigma} (1 - b)^{-1/\sigma} \int_0^T e^{A(r) t}\, dt + (1 - b)^{-1},$$

the integral is positive and does not depend on $b$ or $\chi$. Both $(1 - b)^{-1/\sigma}$ and $(1 - b)^{-1}$ are strictly increasing in $b \in [0, 1)$, and $\chi^{-1/\sigma}$ is strictly decreasing in $\chi > 0$. So $D$ strictly increases with $b$ and strictly decreases with $\chi$, and $\alpha(r)$ moves the other way. Part 1, applied pointwise with the distribution of $r$ fixed, gives the comparisons of the tail exponent.

## Sources
- J. Benhabib, A. Bisin and S. Zhu, "The distribution of wealth and fiscal policy in economies with finitely lived agents", *Econometrica* 79(1):123–157, 2011, <https://doi.org/10.3982/ECTA8416> (version read: the typeset journal article): Section 4.2, Proposition 2, and Section 4.3, Proposition 3 (the estate tax), with their proofs in Appendix B. The source proves them for Markov returns through the dominant root of a matrix; this page states the i.i.d. case. The effect of the capital income tax in Proposition 3, which needs $\alpha$ to increase in $r$, is a planned statement of this card.
