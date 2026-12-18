# Farach-Kannan-Warnow optimal L-infinity ultrametric fitting

An ultrametric closest to a given dissimilarity in the maximum norm, and an ultrametric squeezed between given lower and upper bound matrices, can both be computed in time linear in the size of the matrix.

Let $X$ be a set of $n$ taxa. A dissimilarity is a symmetric nonnegative function on $X\times X$ vanishing on the diagonal; an ultrametric here is a dissimilarity $u$ with $u(x,z)\le\max\{u(x,y),u(y,z)\}$, zero off-diagonal values being allowed. For dissimilarities $\ell\le h$ the sandwich problem asks for an ultrametric $u$ with $\ell\le u\le h$; the $L_\infty$ problem asks, for a dissimilarity $d$, for an ultrametric minimizing $\lVert u-d\rVert_\infty=\max_{x,y}\lvert u(x,y)-d(x,y)\rvert$.

**Theorem (Farach–Kannan–Warnow, 1995).** Under the hypotheses above, the sandwich problem can be decided and a solution constructed, and an $L_\infty$-optimal ultrametric computed, in $O(n^2)$ time:

$$
\min_{u\ \text{ultrametric}}\ \lVert u-d\rVert_\infty\ \ \text{and an optimal }u\ \text{are computable in }O(n^2)\ \text{time}.
$$

Allowing zero distances makes the set of ultrametrics closed, so the minimum is attained. The construction uses minimum spanning trees and the subdominant ultrametric, the largest ultrametric below a dissimilarity, which is computed by single linkage; by contrast, the analogous $L_\infty$ fitting problem for additive tree metrics is NP-hard.

## Depends on

- [Ultrametrics satisfy the four-point condition](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/four-point-condition.md)

## Proof depends on

- [Single linkage gives the maximal subdominant ultrametric](../../../../ComputerScience/machine-learning/unsupervised-learning/single-linkage-hierarchical-clustering/le-sl-dist.md)
- [Minimum spanning tree of a vertex list](../../../../ComputerScience/approximation-algorithms/double-tree-approximation-for-metric-tsp/is-min-spanning.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Ultrametric sandwich problem and minimum spanning trees.
2. Optimal L-infinity ultrametric via subdominant ultrametric shifted by half the error.
3. Linear-time algorithm and contrast with additive-tree hardness.

## Sources

- [M. Farach, S. Kannan and T. Warnow, *A robust model for finding optimal evolutionary trees*, Algorithmica (1995)](https://doi.org/10.1007/bf01188585)
