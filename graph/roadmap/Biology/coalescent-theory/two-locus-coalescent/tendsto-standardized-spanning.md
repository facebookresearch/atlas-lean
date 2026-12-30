# Tendsto standardized spanning

For each $k = 0, 1, 2, \dots$ let $n_k$ be a natural number and let $N_k > 0$ and $w_k > 0$ be real numbers. Take a sample of $n_k$ haploid gene copies from a population of $N_k$ haploid gene copies ($2D$ for $D$ diploid individuals). Its [genealogy](law.md) is a Kingman tree, in which one unit of time is $N_k$ generations. Independently of the tree, crossovers occur on every branch at rate $1$ per Morgan and generation; all pairs of copies use the same tree and the same crossovers. For two copies $a$ and $b$ let $L_{a,b}$ and $R_{a,b}$ be the distances, in Morgans, from a fixed locus to the [nearest crossover](reach.md) to its left and to its right on the path between $a$ and $b$ in the tree, and let $Y_{a,b}$ be the [indicator](hit.md) of the event $L_{a,b} + R_{a,b} \ge w_k$.

Suppose that, as $k \to \infty$ (the [scaling regime](regime.md)),

$$n_k \to \infty, \qquad N_k w_k \to \infty, \qquad \frac{N_k w_k}{n_k^2} \to 0, \qquad \frac{n_k}{N_k w_k} \to 0.$$

Then the standardized number of pairs with $Y_{a,b} = 1$,

$$\frac{\sum_{\{a, b\}} (Y_{a,b} - \mathbb{E} Y_{a,b})}{\sqrt{\sum_{\{a, b\}} \operatorname{Var} Y_{a,b}}},$$

converges in distribution to the standard normal law. Both sums run over the unordered pairs of the $n_k$ copies. For $n_k \le 1$ there is no pair, and the quotient is $0$.

The source states this limit only under a further condition, its condition 3: for every pair $\{a, b\}$, if $T$ is the sum of $Y_{c,d} - \mathbb{E} Y_{c,d}$ over all other pairs $\{c, d\}$, then the conditional expectation of $(Y_{a,b} - \mathbb{E} Y_{a,b})\, T$ given $T$ is nonnegative. The statement here does not assume condition 3. The source does not prove the limit without it.

## Sources

- S. D. Temple and E. A. Thompson, *Identity-by-descent segments in large samples*, Theoretical Population Biology (2025), Theorem 3.3, <https://doi.org/10.1016/j.tpb.2025.06.003>.
