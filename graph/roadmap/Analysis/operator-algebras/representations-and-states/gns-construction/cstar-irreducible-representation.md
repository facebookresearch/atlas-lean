# Irreducible representation of a C*-algebra

Let $A$ be a C\*-algebra and $H$ a complex Hilbert space. A representation of $A$ on $H$ is a $*$-homomorphism $\pi\colon A \to B(H)$ into the bounded linear operators on $H$. It is *irreducible* if $\pi$ is not the zero map and the only closed linear subspaces $M \subseteq H$ that are invariant under $\pi(A)$, meaning that $\pi(a)M \subseteq M$ for every $a \in A$, are $M = \{0\}$ and $M = H$. We exclude the zero representation: the zero map passes the invariant-subspace test whenever $H$ has dimension at most one. If $A$ is unital, an irreducible representation satisfies $\pi(1) = I$, since $\pi(1)$ is a projection whose range is a closed invariant subspace, nonzero because $\pi$ is not the zero map; so it is also a representation in the unital sense.

## Depends on

- [C*-algebra, not necessarily with an identity element](../../cstar-foundations/cstar-algebra.md)
- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) over $\mathbb C$.
- [Representation by bounded operators](../naimark-problem-for-nonseparable-calgebras/representation.md), without assuming that $\pi$ preserves a unit. The [unital convention](cstar-representation.md) requires $\pi(1)=I$ when $A$ has an identity.
- [Closed linear subspace](../../../../Topology/topological-modules/closed-linear-subspace.md)
- [Invariance under a representation](../naimark-problem-for-nonseparable-calgebras/is-invariant.md): $M$ must be an [invariant subspace](../../../../LinearAlgebra/linear-maps-and-duality/invariant-subspace.md) for every operator $\pi(a)$, $a\in A$.

## Proof depends on

None.

## Sources

- Marco Thill, *Introduction to Normed \*-Algebras and their Representations*, 6th ed., [arXiv:0807.4242v1](https://arxiv.org/abs/0807.4242v1) (2008), (1.14), p. 5; (22.1)–(22.2), p. 85; (23.1)–(23.2), p. 91; (31.1), p. 133. Thill calls invariant subspaces of a $*$-representation reducing subspaces and assumes $H\ne\{0\}$ in §31.
- ATLAS, [the irreducibility criterion](../naimark-problem-for-nonseparable-calgebras/is-irreducible.md) for bundled complex Hilbert spaces and [unit preservation for nonzero irreducible representations](../postliminal/map-one-eq-one-of-nonzero-irreducible-re.md).
- Gerard J. Murphy, C*-Algebras and Operator Theory, Academic Press, 1990 (not read; unverified).
