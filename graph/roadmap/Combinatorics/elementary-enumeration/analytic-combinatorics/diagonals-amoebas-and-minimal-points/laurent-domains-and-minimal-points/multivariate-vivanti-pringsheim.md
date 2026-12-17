# Multivariate Vivanti–Pringsheim theorem

Let $d\ge 1$ and let

$$f(z)=\sum_{k\in\mathbb N^d} a_k z^k$$

be a power series convergent on a neighbourhood of the origin. Assume that every $a_k$ is real and that all but finitely many $a_k$ are nonnegative. Let $D$ be its domain of absolute convergence, on which the sum is holomorphic, and let $S$ be its singular set: a point belongs to $S$ when the function can be holomorphically continued to an open set having that point on its boundary, but cannot be continued to the point itself. For every $w\in S\cap(\mathbb C\setminus\{0\})^d$, the point $w$ lies on $\partial D$ if and only if $(|w_1|,\ldots,|w_d|)$ lies in $S\cap\partial D$.

## Depends on

- [Domain of absolute convergence of a Laurent series](laurent-convergence-domain.md)

## Proof depends on

- [Logarithmic convexity of Laurent convergence](log-convex-laurent-convergence.md)
- [Positive boundary points are singular for power series with nonnegative coefficients](positive-boundary-singularity-for-nonnegative-power-series.md)

## Proof outline

Subtracting the polynomial formed by the finitely many terms with $a_k<0$ changes neither the set of absolute convergence nor whether the sum continues holomorphically to a given point, so the lemma applies to the remaining series. Absolute convergence depends only on $(|z_1|,\ldots,|z_d|)$, so $w\in\partial D$ exactly when $(|w_1|,\ldots,|w_d|)\in\partial D$. At such a positive point the sum, holomorphic on $D$, cannot be continued by the lemma, so the point lies in $S$.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §6.4, Definitions 6.30 and 6.37 and Proposition 6.38, printed pp. 169, 172–173. <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
