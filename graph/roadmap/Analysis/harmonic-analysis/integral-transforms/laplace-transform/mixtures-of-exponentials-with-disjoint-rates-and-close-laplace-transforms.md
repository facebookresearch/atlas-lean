# Mixtures of exponentials with disjoint rates and close Laplace transforms

Let $n\ge1$ be an integer and $0<\varepsilon\le\frac12$. For $0\le j\le n$ put

$$
T_j=1-\varepsilon+\frac{2\varepsilon j}n,\qquad p_j=2^{1-n}\binom nj .
$$

Let $\mu$ be the measure with the mass $p_j$ at $T_j$ for the even $j$, and $\nu$ the measure with the mass $p_j$ at $T_j$ for the odd $j$. Then $\mu$ and $\nu$ are probability measures with $\lfloor n/2\rfloor+1$ and $\lceil n/2\rceil$ atoms in $[1-\varepsilon,1+\varepsilon]$. They have no atom in common, so their total-variation distance $\sup_A|\mu(A)-\nu(A)|$ is $1$. For all $d\ge0$

$$
\int e^{-Td}\,\mu(dT)-\int e^{-Td}\,\nu(dT)=2^{1-n}\,e^{-(1-\varepsilon)d}\bigl(1-e^{-2\varepsilon d/n}\bigr)^n,
$$

and this number is between $0$ and $2\,(2\varepsilon/e)^n$.

For $n=2k-1$ both measures have $k$ atoms. So for each $k$ there are two mixtures of $k$ exponentials, with rates that are all different, whose curves differ by at most a constant times $\varepsilon^{2k-1}$ on the whole half-line. For $n=2$ the measures are $\frac12(\delta_{1-\varepsilon}+\delta_{1+\varepsilon})$ and $\delta_1$.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Total variation distance between finite measures](../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Binomial theorem in a commutative semiring](../../../../Combinatorics/binomial-coefficients/binomial-sums/binomial-theorem.md)

## Expansion

A good expansion adds a lower bound of the same order in $\varepsilon$ for all pairs of mixtures of $k$ exponentials with rates in $[1-\varepsilon,1+\varepsilon]$ whose rates are far apart relative to $\varepsilon$.

## Related topics

- [Sharp support separation for two exponential records on a grid](sharp-support-separation-for-two-exponential-records-on-a-grid.md): two different mixtures as here have different values at one of any $2k$ equally spaced points.

## Sources

- The statement and its proof are derived here.
