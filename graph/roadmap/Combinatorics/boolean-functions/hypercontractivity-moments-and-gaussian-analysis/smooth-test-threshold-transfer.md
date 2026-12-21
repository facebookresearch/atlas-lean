# A bound for smooth tests yields a shifted threshold bound

There is an absolute $C>0$ with the following property. Let $X,Y$ be real scores sampled
uniformly from finite nonempty seed sets. Suppose that for every three-times continuously
differentiable test whose third derivative has magnitude at most $M\ge0$, the two test
means differ by at most $\gamma M$, where $\gamma\ge0$. For every threshold $u$ and width
$h>0$, the probability that $X\le u$ is between the probabilities that $Y\le u-h$ and
$Y\le u+h$, with additive error $C\gamma/h^3$ on either side. In particular any $h$ with
$h^4\ge C\gamma$ gives vertical as well as horizontal error at most $h$.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Figure 11.2, p. 354, describes smoothing a threshold; Corollary 11.61, p. 357, gives a shifted probability bound in the invariance principle for sums. The implication from an abstract smooth-test error bound for the two finite score laws is proved here.
