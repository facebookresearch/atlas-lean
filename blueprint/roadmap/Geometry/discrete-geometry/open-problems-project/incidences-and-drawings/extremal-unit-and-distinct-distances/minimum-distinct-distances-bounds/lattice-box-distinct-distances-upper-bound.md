# Lattice boxes bound the minimum distance count from above

For each fixed integer $d\ge3$ there is a constant $C_d>0$ such that for every integer $n\ge1$ there exists a set of $n$ distinct points in Euclidean $\mathbb R^d$ that determines at most $C_d n^{2/d}$ distinct distances, including zero. In dimension three this gives the upper exponent $2/3$.

## Depends on

- [Minimum number of distinct distances](../../../../part-01/distinct-and-unit-distances/minimal-distinct-distances.md).

## Proof depends on

Put $m=\lceil n^{1/d}\rceil$. A set of $n$ sites exists inside the box $\{0,\ldots,m-1\}^d$. The square of any distance between such sites is the sum of $d$ squared integer coordinate differences, so is an integer from $0$ to $d(m-1)^2$. Each resulting squared value gives at most one distance. There are at most $d(m-1)^2+1$ values, which is at most $(d+1)n^{2/d}$. This is a construction for an upper bound on the minimum, not an upper bound on the distance count in every set.

## Sources

- J. Solymosi and V. H. Vu, [*Near optimal bounds for the Erdős distinct distances problem in high dimensions*](https://doi.org/10.1007/s00493-008-2099-1), *Combinatorica* 28 (2008), 113–125, §1, lattice construction on p. 113.
