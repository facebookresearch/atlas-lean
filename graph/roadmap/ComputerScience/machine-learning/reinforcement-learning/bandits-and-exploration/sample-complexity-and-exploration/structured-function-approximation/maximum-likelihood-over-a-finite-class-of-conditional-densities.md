# Maximum likelihood over a finite class of conditional densities with adaptive covariates

Let $\nu$ be a $\sigma$-finite measure on $\mathcal Y$ and let $\mathcal F$ be a finite class of conditional densities: every $f\in\mathcal F$ is a measurable function $f(y\mid x)\ge0$ with $\int f(y\mid x)\,d\nu(y)=1$ for every $x\in\mathcal X$. Let $f^\star\in\mathcal F$. The data $(x_1,y_1),\dots,(x_n,y_n)$ are drawn one after the other: given the earlier pairs, $x_i$ has a law $D_i$ that may depend on them, and given these pairs and $x_i$, the law of $y_i$ has the density $f^\star(\cdot\mid x_i)$. Let $\hat f\in\mathcal F$ maximize $\prod_{i=1}^nf(y_i\mid x_i)$ over $\mathcal F$, with any rule for ties. Then, for every $0<\delta<1$, with probability at least $1-\delta$,

$$
\sum_{i=1}^n\mathbb E_{x\sim D_i}\Bigl[d_{\mathrm{TV}}\bigl(\hat f(\cdot\mid x),f^\star(\cdot\mid x)\bigr)^2\Bigr]\le2\log\frac{|\mathcal F|}{\delta},
$$

where $d_{\mathrm{TV}}(f,g)=\frac12\int|f-g|\,d\nu$ is the [total variation distance](../../../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md) of the two laws. The same holds with the factor $2$ replaced by $1$ for the squared [Hellinger distance](../../../../../../Probability/convergence-of-measures/distances-between-probability-measures/hellinger-distance/hellinger-dist.md) in place of $d_{\mathrm{TV}}^2$.

In the expectations $\hat f$ and $D_i$ are the ones determined by the data, and $x$ is a fresh draw from $D_i$. No lower bound on the densities is assumed.

## Depends on

- [Total variation distance between finite measures](../../../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)
- [Hellinger distance](../../../../../../Probability/convergence-of-measures/distances-between-probability-measures/hellinger-distance/hellinger-dist.md)

## Proof depends on

- [Hellinger distance through densities against any dominating measure](../../../../../../Probability/convergence-of-measures/distances-between-probability-measures/hellinger-distance/hellinger-dist-with-density.md)
- [Total variation is at most √2 times Hellinger](../../../../../../Probability/convergence-of-measures/distances-between-probability-measures/hellinger-distance/total-variation-dist-div-sqrt-two-le-hel.md)

## Expansion

A good expansion gives a page for the exponential moment bound for half of the log-likelihood ratio of a fixed $f$ against $f^\star$, and then takes a union bound over the class. For independent data from one of finitely many laws on a countable set see [the Hellinger consistency of maximum likelihood over a finite family](../../../../../../Probability/statistical-estimation/minimax-lower-bounds/robust-hypothesis-selection/finite-family-mle-hellinger-bound.md).

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, "FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs", Advances in Neural Information Processing Systems 33 (NeurIPS 2020), numbers from arXiv:2006.10814v2, <https://arxiv.org/abs/2006.10814v2>, Appendix E, Theorem 21 with its proof, Lemmas 24 and 25 and Remark 23, for the total-variation bound. The form given here and its proof are derived here.
