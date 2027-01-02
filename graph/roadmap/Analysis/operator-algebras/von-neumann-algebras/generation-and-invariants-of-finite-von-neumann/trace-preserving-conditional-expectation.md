# Trace-preserving conditional expectation as an orthogonal projection

Let $M$ be a unital von Neumann algebra with a faithful normal tracial state
$\tau$, and let $B\subseteq M$ be a von Neumann subalgebra with the same unit.
A conditional expectation onto $B$ is a complex-linear map $E:M\to B$ fixing
$B$ pointwise, sending positive elements to positive elements and satisfying
$E(bxc)=bE(x)c$ for $b,c\in B$ and $x\in M$.

There is a unique such map with $\tau(E(x))=\tau(x)$ for every $x\in M$.
It satisfies

$$
\widehat{E(x)}=e_B\widehat x \qquad (x\in M),
$$

where $\widehat x$ is the vector of $x$ in the completion $L^2(M,\tau)$ for
$\|x\|_2=\sqrt{\tau(x^*x)}$ and $e_B$ is the orthogonal projection onto the
closure of $\{\widehat b:b\in B\}$ in that Hilbert space.

## Depends on

- [Faithful normal tracial states](faithful-normal-tracial-state.md)
- [GNS completion of the state](../../representations-and-states/universal-representation/state-gnspace.md)
- [Coefficient map into the completion](../../representations-and-states/unitization-comparison/to-gns.md)
- [Orthogonal projection onto a closed subspace](../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)

## Proof depends on

- [Commutant in the tracial standard representation](tracial-commutant.md), applied to $B$ with the restricted trace.
- [Vanishing of vectors in the GNS completion](../../representations-and-states/gns-construction/to-gns-eq-zero-iff.md)

## Sources

- Adrian Ioana, [*Von Neumann Algebras*](https://mathweb.ucsd.edu/~aioana/von%20Neumann%20algebras.pdf), UC San Diego graduate lecture notes, Winter 2019, §10.2, p. 23 (completion), and §10.5, p. 27, Definition 10.23 and Proposition 10.24, including the projection formula in its proof.
