# Goldbach–Euler sum over perfect powers

Let $P=\{a^b:a,b\in\mathbb N,\ a\ge2,\ b\ge2\}$, interpreted as a
set, so that repeated representations of a perfect power give only one
member. Then

$$
\sum_{m\in P}\frac1{m-1}=1.
$$

Equivalently, the reciprocal sum of the set $\{m-1:m\in P\}$ is $1$.
The first denominators are $3,7,8,15,24,26,31,\ldots$. In particular, the
unshifted series $\sum_{m\in P}1/m$ also converges. The number $1$ is
excluded from $P$, so no denominator vanishes.

## Depends on

The perfect-power set and its shifted denominator set are defined above.

## Proof depends on

The multiplicity accounting and convergent-series argument are specified
under Expansion.

## Expansion

Partition positive powers by their unique base that is not itself a perfect
power. Prove the reindexing to the nonnegative double series
$\sum_{a\ge2}\sum_{b\ge2}a^{-b}=\sum_{a\ge2}1/(a(a-1))=1$,
including why multiplicities on the two sides agree after expanding
$1/(m-1)$. Do not sum $1/(a^b-1)$ over all pairs $(a,b)$, and do not subtract
two divergent harmonic series.

## Sources

- Pelegrí Viader, Lluís Bibiloni and Jaume Paradís, *On a Series of Goldbach
  and Euler*, American Mathematical Monthly 113 (2006), 206–220,
  <https://doi.org/10.2307/27641889>. Readable authors' version, §1,
  Goldbach–Euler Theorem (explicitly avoiding repeated perfect powers),
  and §5 for a convergent-series proof:
  <https://econ-papers.upf.edu/papers/776.pdf>.
