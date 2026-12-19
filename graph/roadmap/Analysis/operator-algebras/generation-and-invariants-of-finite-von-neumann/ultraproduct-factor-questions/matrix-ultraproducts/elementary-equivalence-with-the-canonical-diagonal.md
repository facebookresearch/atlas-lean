# Elementary equivalence with the canonical diagonal

**Theorem (Alekseev–Thom, Theorem C(2), Section 1, p. 2).** Let $M$ and $N$ be tracial ultraproducts of complex matrix algebras with normalized traces, with dimensions tending to infinity along their respective nonprincipal ultrafilters. In each ultraproduct let $D$ denote its canonical diagonal, obtained by taking the ultraproduct of the coordinate diagonals. If $M$ and $N$ are elementarily equivalent as tracial von Neumann algebras, then they remain elementarily equivalent when each is expanded by the following predicate on its operator-norm unit ball:

$$
x\longmapsto \inf_{y\in D,\ \|y\|\leq 1}\|x-y\|_2.
$$

Here $\|\cdot\|$ is the operator norm and $\|x\|_2=\tau(x^*x)^{1/2}$ for the trace $\tau$ of the ambient ultraproduct.

## Proof idea

Alekseev and Thom use uniform continuous first-order formulas $\Delta(z)$ and $\delta(x;z)$ in the language of tracial von Neumann algebras, with $z$ a tuple of six contractions. In every such ultraproduct the zero set of $\Delta$ is nonempty. Each tuple $z$ in that zero set codes an internal maximal abelian subalgebra $D_z$: for every contraction $x$, the value $\delta(x;z)$ is the $2$-norm distance from $x$ to the operator-norm unit ball of $D_z$. By unitary conjugacy in the ambient algebra, expanding by this predicate gives a pair isomorphic to the canonical diagonal expansion. Thus a sentence in the expanded language can be evaluated using $\delta(x;z)$ in place of the added predicate, and its value is independent of which zero of $\Delta$ is chosen. This uniform coding is what lets elementary equivalence of the ambient algebras transfer to their canonical diagonal expansions.

## Depends on

- [Tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md)

## Proof depends on

- [Unitary conjugacy of internal maximal abelian subalgebras](unitary-conjugacy-of-internal-maximal-abelian-subalgebras.md)

## Sources

- V. Alekseev and A. Thom, [The metric theory of tracial matrix algebras does not converge](https://arxiv.org/abs/2611.22822v1), preprint, Section 1, Theorem C(2) and the description of $\Delta$ and $\delta$, p. 2; Section 2, trace and norm conventions, p. 4.
