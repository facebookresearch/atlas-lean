# Coordinatewise convergence without weak convergence in $\ell^2$

In the complex sequence space $\ell^2(\mathbb N)$, index the coordinates starting at $1$. For each $n\ge 1$, let $e_n$ have entry $1$ at $n$ and $0$ elsewhere, and put $u_n=n e_n$. For each fixed $k$, the $k$-th entry of $u_n$ tends to $0$ as $n\to\infty$. Yet the sequence $(u_n)$ is unbounded in norm and has no weak limit.

Indeed, the single test vector $v=(k^{-3/4})_{k\ge1}$ belongs to $\ell^2(\mathbb N)$ and gives $\langle u_n,v\rangle=n^{1/4}$. These pairings do not converge. A weak limit $u$ would require $\langle u_n,y\rangle\to\langle u,y\rangle$ for every $y\in\ell^2(\mathbb N)$.

## Depends on

- [The sequence space $\ell^2(\mathbb{N}, \mathbb{K})$](../../../operator-theory/integral-and-multiplication/ces-ro-operator/cesaro-space.md)
- [The unit vectors form a Schauder basis of ℓᵖ](../../../banach-spaces/sequence-spaces/schauder-basis-of-p/lp-schauder-basis.md)
- [Hilbert space](../../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bounded sequences](../../../sequences-and-series/summability/permanent-summability-methods/is-bounded.md): applied to the sequence of norms.

## Proof depends on

- [Square-summable sequences lie in ℓ²](../../../operator-theory/compact-and-fredholm/hilbert-schmidt-operators/mem-p-of-summable-norm-sq.md)

## Expansion

Attach the square-summability estimate for the test vector and the coordinate-vector inner-product formula of Example 8.38, p. 204, used to compute the divergent pairing in Example 8.42, p. 206.

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis* (World Scientific, 2001), §8.6, [Example 8.42, p. 206](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=20), for the rescaled vectors, coordinate limits and explicit test vector; [opening definition and Example 8.38, p. 204](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=18), for weak convergence by inner products and the indexing of the coordinate vectors.

## Related topics

- [An orthonormal sequence tends weakly to $0$](tendsto-apply-at-top-zero.md)
- [Weakly convergent sequences are norm-bounded (weak topology form)](../../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/bdd-above-norm-range-of-tendsto-weak-spa.md)
