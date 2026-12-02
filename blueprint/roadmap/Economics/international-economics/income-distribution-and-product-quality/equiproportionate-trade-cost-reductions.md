# Equiproportionate trade-cost reductions benefit all income groups

In the setting of the [trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md), with $0 < L < H$ and Assumption 1 of the model ($\theta_L < \theta_H$), consider shipping costs $(t_L, t_H)$ and $(t'_L, t'_H)$, with $\lambda_q = e^{-t_qq/\theta_q}$ and $\lambda'_q = e^{-t'_qq/\theta_q}$, such that

$$\frac{1 + \lambda'_L}{1 + \lambda_L} = \frac{1 + \lambda'_H}{1 + \lambda_H} = s > 1.$$

For each country $k$ let $\tilde n^k_q$ and $\tilde n'^k_q$ be the positive solutions of the country-$k$ equations before and after (the effective numbers of firms of the trade equilibrium, when it exists), and let $v^k(y) = (\tilde n^k_H)^{\theta_H}\phi_H(y) + (\tilde n^k_L)^{\theta_L}\phi_L(y)$ and $v'^k$ likewise, the index with which, in the source, the average welfare of consumers with income $y$ in country $k$ increases.

**Theorem.** In each country $k$:

1. $\dfrac{\tilde n'^k_H}{\tilde n^k_H} > s > \dfrac{\tilde n'^k_L}{\tilde n^k_L} > 1$;
2. $v'^k(y) > v^k(y)$ for every income $y$.

**Proof.** Fix $k$ and put $x'_q = x_q/(1 + \lambda_q)$. The country-$k$ equations after the change read $x'_q/s = N^k\,\mathbb E^k[\cdots]$, that is $x'_q = sN^k\,\mathbb E^k[\cdots]$, with the same bracket as before. So $(\tilde n'^k_L, \tilde n'^k_H)$ is the autarky equilibrium with both segments active for break-even sales $x'_q$, income distribution $G^k$ and population $sN^k$, and $(\tilde n^k_L, \tilde n^k_H)$ is the one for population $N^k$ (both unique by the [unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md)). Part 1 of [market size and the numbers of varieties in autarky](market-size-and-autarky-varieties.md), applied with $N = N^k < N' = sN^k$, gives (1), and part 2 gives (2).

## Depends on

- [Trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md)

## Proof depends on

- [Unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md)
- [Market size and the numbers of varieties in autarky](market-size-and-autarky-varieties.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section IV, footnote 23 on p. 741 (an equiproportionate rise in $1 + \lambda_H$ and $1 + \lambda_L$ has the same impact on the effective numbers of products in country $k$ as a similar percentage increase in its population; the effective number of high-quality products expands more than in proportion, that of low-quality products less than proportionately), the last sentences of footnote 24 on p. 742 (such declines "must benefit all income groups because such a fall in transport costs results in larger numbers of both low-quality and high-quality products"), Appendix C, p. 760, and the welfare index $v^k(y)$ on p. 741. The page proves the comparison for a discrete change and states the welfare part for the index, not for welfare itself. Read in the published version.
