# Testing weak convergence against an orthonormal basis

Let $(b_i)_{i\in I}$ be an orthonormal basis of a Hilbert space $H$ over $\mathbb K$, where $\mathbb K$ is the real or complex field: the $b_i$ have norm one, $\langle b_i,b_j\rangle=0$ for $i\ne j$, and their finite linear combinations are dense in $H$ in norm. Fix a vector $x\in H$ and a sequence $(x_n)$ in $H$. The following conditions are equivalent:

1. The sequence converges weakly to $x$: for every $y\in H$, the scalars $\langle x_n,y\rangle$ converge to $\langle x,y\rangle$.
2. There is a real constant $M$ with $\|x_n\|\le M$ for every $n$, and for each $i\in I$ one has $\langle x_n,b_i\rangle\to\langle x,b_i\rangle$ as $n\to\infty$.

## Depends on

- [Hilbert space](../../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md): the norm closure of the finite linear combinations is all of the space.
- [Bounded sequences](../../../sequences-and-series/summability/permanent-summability-methods/is-bounded.md): boundedness here is that of the sequence of norms.

## Proof depends on

- [Riesz representation theorem for Hilbert spaces](../../riesz-representation-hilbert.md): inner-product testing gives convergence under every continuous linear functional, using conjugate symmetry if the fixed vector is in the other slot.
- [Weakly convergent sequences are norm-bounded](../../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/bdd-above-norm-range-of-forall-tendsto.md): boundedness follows by testing against every continuous linear functional supplied by Riesz representation.

## Expansion

Attach the finite-linear-combination rule that extends convergence of basis pairings to convergence on their span, and the dense-set criterion of §8.6, Theorem 8.40, pp. 205–206, for that norm-dense span.

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis* (World Scientific, 2001), §8.6, [Example 8.41, p. 206](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=20), for the equivalence; [opening definition, p. 204](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=18), for the all-vector pairing condition.
