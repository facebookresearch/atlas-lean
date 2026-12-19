# Equal coordinates maximize an elementary symmetric polynomial at fixed sum

Let $n\ge 1$ and $1\le j\le n$ be integers, and let $s\ge 0$ be real. Among all vectors $z=(z_1,\ldots,z_n)$ of nonnegative real numbers with $\sum_{i=1}^n z_i=s$, the $j$th elementary symmetric polynomial attains its maximum at $(s/n,\ldots,s/n)$. In other words,

$$
\sum_{1\le i_1<\cdots<i_j\le n}z_{i_1}\cdots z_{i_j}
\le \binom{n}{j}\left(\frac{s}{n}\right)^j.
$$

## Depends on

- [Elementary symmetric polynomials](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/elementary-polynomials.md)

## Proof depends on

- [Number of fixed-cardinality subsets](../../../SetTheory/finite-sets/card-powerset-card.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md)
- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)

## Sources

- Jeanette P. Schmidt, Alan Siegel and Aravind Srinivasan, [*Chernoff-Hoeffding Bounds for Applications with Limited Independence*](https://www.cs.umd.edu/~srin/PDF/ch-bounds.pdf), *SIAM Journal on Discrete Mathematics* 8 (1995), §2.1, pp. 5–6 of the authors' copy (definition of $S_j$, Lemma 2 and inequality (2)).
