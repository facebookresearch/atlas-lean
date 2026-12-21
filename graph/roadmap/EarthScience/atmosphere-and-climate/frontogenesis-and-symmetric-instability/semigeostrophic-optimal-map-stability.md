# Stability of optimal maps from a fixed volume measure

Let $d\ge1$, let $\Omega\subset\mathbb R^d$ be a bounded open set of volume one and put $\lambda_\Omega=\mathcal L^d|_\Omega$. Let $\mu$ and $\mu_n$ for $n\ge1$ be Borel probability measures on $\mathbb R^d$ with finite second moments. Write $M$ and $M_n$ for the optimal transport maps from $\lambda_\Omega$ to $\mu$ and $\mu_n$, respectively, for the squared Euclidean cost. The maps are taken up to $\lambda_\Omega$-almost everywhere equality.

For every $1<r\le2$,

$$
 W_r(\mu_n,\mu)\longrightarrow0
 \quad\Longleftrightarrow\quad
 \int_\Omega |M_n(x)-M(x)|^r\,dx\longrightarrow0.
$$

The order $r$ is the exponent in the Wasserstein distance and the convergence norm. The maps in both directions of the equivalence minimize the **quadratic** cost.

## Depends on

- [Monge transport maps and costs](../../../MeasureTheory/optimal-transport/geometric-and-dynamic-optimal-transport/monge-optimal-transport-problem.md)
- [Wasserstein distance](../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)

## Proof depends on

- [Brenier's theorem](../../../MeasureTheory/optimal-transport/brenier-s-theorem/brenier.md)
- [Wasserstein convergence, weak convergence and moments](../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-convergence/tendsto-wasserstein-iff.md)
- [Local Sobolev compactness on interior balls](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md)
- [Dominated convergence](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- M. Feldman and A. Tudorascu, [*On the semi-geostrophic system in physical space with general initial data*](https://people.math.wisc.edu/~mfeldman2/lpubl/sgrelaxed02-12-2015.pdf), Arch. Ration. Mech. Anal. 218 (2015), 527–551, author's copy, §3, Proposition 3.4, (3.11) and proof on pp. 16–17, in the unit-mass normalization of p. 2.
