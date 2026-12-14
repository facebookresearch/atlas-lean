# Dominant simple pole of a positive linear system

Let $T(z)$ be the [transfer matrix](transfer-matrix-of-a-sized-graph.md) of a sized graph with positive edge weights on the vertices $1,\ldots,m$ that is [irreducible and aperiodic](irreducible-aperiodic-sized-graph.md). Let $V(z)$ be a column of $m$ polynomials with nonnegative coefficients, not all identically zero, and let $Y(z)=(I-T(z))^{-1}V(z)$ be the solution of $Y=V+TY$ in formal power series, whose entries are combinations of the [walk series by total size](sized-walk-resolvent.md).

**Lemma.** The polynomial $C(z)=\det(I-T(z))$ has a unique dominant root $\rho>0$: every other complex root of $C$ has modulus greater than $\rho$. This root is a simple zero of $C$. Each component $Y_i(z)$ has a unique [dominant singularity](../poles-and-periodicity/dominant-singularity.md) at $z=\rho$, which is a simple pole, and $Y_i(z)=B_i(z)/C(z)$ for a polynomial $B_i$ with $B_i(\rho)\ne0$.

## Expansion

The source states this from Perron–Frobenius theory and the results on sized graphs, without the steps that connect them to the determinant and to each component. A good expansion adds settling sources for two prerequisites:
- the smallest positive root of $\det(I-T(z))$ is the reciprocal of the dominant eigenvalue of the relay graph's matrix and is a simple zero (Note V.44, p. 358, states the first part without proof);
- for every component, the pole at $\rho$ does not cancel against the numerator.

## Depends on

- [Transfer matrices of sized graphs](transfer-matrix-of-a-sized-graph.md)
- [Irreducible and aperiodic sized graphs](irreducible-aperiodic-sized-graph.md)
- [Walk generating functions by total size](sized-walk-resolvent.md)
- [Dominant singularities of a Taylor series](../poles-and-periodicity/dominant-singularity.md)

## Proof depends on

- [Path asymptotics in an irreducible aperiodic sized graph](sized-graph-path-asymptotics.md)
- [Dominant pole of the walk series of an irreducible matrix](dominant-pole-of-walk-series.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009: §IX.6, (50)–(51) and the paragraph after them, printed pp. 664–665; §V.6.2, Corollary V.1 and Note V.44, printed p. 358. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
