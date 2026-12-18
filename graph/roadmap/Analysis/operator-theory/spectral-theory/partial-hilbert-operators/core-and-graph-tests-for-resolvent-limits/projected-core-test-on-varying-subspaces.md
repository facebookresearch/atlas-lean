# Projected core test on varying subspaces

Let $A$ be self-adjoint on a separable complex Hilbert space $H$ and $A_n$ self-adjoint on closed subspaces $H_n\subseteq H$. Their orthogonal projections $P_n$ are assumed to satisfy $P_nx\to x$ for every $x\in H$. Let $D_0\subseteq D(A)$ be a core: the graph of the restriction to $D_0$ is dense in the graph of $A$. Suppose that for each $u\in D_0$ the vector $P_nu$ belongs to $D(A_n)$ for all sufficiently large $n$, and $A_nP_nu\to Au$ in $H$.

Then $A_n$ converges to $A$ in strong resolvent sense: at $i$, for every $x\in H$,

$$\|(A_n-iI)^{-1}P_nx-(A-iI)^{-1}x\|\longrightarrow0.$$

The eventual domain condition is tested separately on each core vector.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [A complete subspace has an orthogonal projection](../../../../hilbert-spaces/of-complete-space.md)
- [Essentially self-adjoint operator and core](../../../symmetric-and-closed-unbounded-operators/essentially-self-adjoint-operator-and-core.md)
- [Closedness of a partial linear map](../closed-partial-linear-map.md)

## Proof depends on

- [Inner product on a finite ℓ² product of inner product spaces](../../../../hilbert-spaces/hilbert-direct-sum-finite.md): extend $A_n$ by zero on the orthogonal complement; there its resolvent at $i$ acts as multiplication by $i$.
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): on the dense set the resolvents are uniformly bounded, so vectorwise convergence extends to all of $H$.
- [A self-adjoint resolvent at i is a contraction](self-adjoint-resolvent-at-i.md)
- [The shifted image of a self-adjoint core is dense](core-image-dense-at-i.md)
- [Uniformly bounded operators converge strongly if they converge on a dense set](strong-convergence-from-dense-set.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=193), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.6, projected subspace convention after (6.49), p. 179, and Lemma 6.36 with its direct-sum proof, p. 181; §1.6, Lemma 1.14(iii), p. 57.
