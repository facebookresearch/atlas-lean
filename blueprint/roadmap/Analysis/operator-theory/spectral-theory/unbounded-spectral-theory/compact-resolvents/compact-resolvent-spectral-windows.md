# Finite spectral windows for a compact-resolvent operator

Let $D$ be densely defined self-adjoint on a complex Hilbert space $H$, with $(D-iI)^{-1}$ compact. For every $R\ge0$, its spectral projection $P_R=\mathbf 1_{[-R,R]}(D)$ has finite-dimensional range.

## Proof sketch

The operator $S=(1+D^2)^{-1}$ is positive and compact, since it is the product of the two nonreal resolvents. Spectral integration gives $\|S\xi\|\ge(1+R^2)^{-1}\|\xi\|$ on $P_RH$. Approximate $S$ in norm by a finite-rank operator with error smaller than this lower bound. If $P_RH$ were infinite dimensional, the approximant restricted to that range would have a nonzero kernel vector, contradicting the lower bound. This works without choosing a separable basis.

## Depends on

- [Spectral integration against a projection-valued measure](../../spectral-integration-against-a-pvm.md)
- [Bounded linear operators between normed spaces](../../../bounded-operators/norms-and-operator-topologies/bounded-linear-operator.md)

## Proof depends on

- [Nonreal resolvents of a self-adjoint operator](../self-adjoint-nonreal-resolvent.md)
- [Exact domains of products of real spectral integrals](../spectral-integral-product-domain.md)
- [The spectral-integral norm identity](../spectral-integral-norm-identity.md)
- [Mem topological Closure finite Rank Submodule](../../../../not-yet-classified/finite-rank-closure/mem-topological-closure-finite-rank-subm.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics 99, AMS, 2009, author edition dated 12 February 2009 — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Theorem 6.6 and its finite-rank-approximation proof, p.136; Theorem 3.1 spectral integration, pp.90–91.
