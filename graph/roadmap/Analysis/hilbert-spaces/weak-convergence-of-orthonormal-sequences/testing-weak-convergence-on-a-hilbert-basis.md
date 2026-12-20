# Testing weak convergence against an orthonormal basis

Let $(b_i)_{i\in I}$ be an orthonormal basis of a Hilbert space $H$ over $\mathbb K$, where $\mathbb K$ is the real or complex field: the $b_i$ have norm one, $\langle b_i,b_j\rangle=0$ for $i\ne j$, and their finite linear combinations are dense in $H$ in norm. Fix a vector $x\in H$ and a sequence $(x_n)$ in $H$. The following conditions are equivalent:

1. The sequence converges weakly to $x$: for every $y\in H$, the scalars $\langle x_n,y\rangle$ converge to $\langle x,y\rangle$.
2. There is a real constant $M$ with $\|x_n\|\le M$ for every $n$, and for each $i\in I$ one has $\langle x_n,b_i\rangle\to\langle x,b_i\rangle$ as $n\to\infty$.

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Closure of a subset](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md): the norm closure of the finite linear combinations is all of the space.
- [Bounded sequences](../../sequences-and-series/summability/permanent-summability-methods/is-bounded.md): boundedness here is that of the sequence of norms.
- [Span of a set of vectors](../../../LinearAlgebra/bases-and-dimension/span.md): the algebraic span uses finite linear combinations, even for an uncountable basis.

## Proof depends on

- [Dense span of the coordinate vectors of a Hilbert basis](../orthogonal-systems-and-general-orthogonal-series/dense-span-of-a-hilbert-basis.md): supplies the dense test set when the basis is given by an isometric coordinate map.
- [Positive-definite real or complex inner product](../inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md): the pairing is linear in the test vector. Convergence on the basis extends to finite linear combinations by addition and multiplication by fixed scalars.
- [Testing weak convergence on a dense subset of a Hilbert space](../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/weak-limits-in-square-integrable-functions/testing-weak-convergence-on-a-dense-set.md): apply the equivalence to the span, not to the set of basis vectors alone.

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis* (World Scientific, 2001), §8.6, [opening definition, p. 204](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=18) for weak convergence by pairings, [Theorem 8.40 and proof, pp. 205–206](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=19) for the dense-set criterion, and [Example 8.41, p. 206](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=20) for the equivalence with boundedness and coordinate convergence (not read; unverified).
- Mathlib, [induction over the span](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Span/Defs.lean#L135-L147 "Submodule.span_induction"), [additivity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Basic.lean#L76-L78 "inner_add_right") and [scalar multiplication in the second slot](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Basic.lean#L116-L117 "inner_smul_right") for the finite-combination step. For the passage from a total orthonormal family to the coordinate representation see [the basis constructor and its underlying family](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L537-L550 "HilbertBasis.mk").
