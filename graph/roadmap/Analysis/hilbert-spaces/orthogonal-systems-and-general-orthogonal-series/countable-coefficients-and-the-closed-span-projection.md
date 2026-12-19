# Countable coefficient support and projection onto an orthonormal span

Let $(e_j)_{j\in J}$ be an orthonormal family in a complex Hilbert space $H$. The index set may be uncountable, and $H$ need not be separable. For each $x\in H$, put $c_j=\langle e_j,x\rangle$, with the inner product linear in its second argument. At most countably many $c_j$ are nonzero. The finite sums $\sum_{j\in F}c_je_j$, directed by inclusion of finite subsets $F\subseteq J$, converge in norm to the orthogonal projection $p$ of $x$ onto $M=\overline{\operatorname{span}}\{e_j:j\in J\}$.

The residual $x-p$ lies in $M^\perp$ and

$$
\|x\|^2=\sum_{j\in J}|c_j|^2+\|x-p\|^2.
$$

Consequently $p$ is the unique point of $M$ nearest to $x$, even when the family does not span all of $H$.

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md): completeness is used for norm convergence; orthonormality means $\langle e_j,e_k\rangle$ is $1$ for $j=k$ and $0$ otherwise.
- [Orthogonal complement in a Hilbert space](../hilbert-projection-theorem/orthogonal-complement.md): the residual must be perpendicular to every vector in the closed span, not only to the finite partial sums.
- [Closed subspaces as ranges of orthogonal projections](../hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): the statement uses the orthogonal projection onto the closed subspace $M$, which exists, is unique and has kernel $M^\perp$.

## Proof depends on

- [Fourier coefficients along an orthonormal family tend to $0$](../weak-convergence-of-orthonormal-sequences/tendsto-inner-cofinite-zero.md): for each positive integer $m$, only finitely many $j$ have $|c_j|\ge1/m$. Their countable union is the support of the coefficients. For a finite set $F$, the vector $p_F=\sum_{j\in F}c_je_j$ satisfies $x-p_F\perp p_F$. Thus $\sum_{j\in F}|c_j|^2=\|p_F\|^2\le\|x\|^2$. Call the supremum of these sums $S$. Choose a finite $F_0$ whose sum exceeds $S-\varepsilon^2$. For two finite supersets of $F_0$, orthonormality makes the squared distance between their sums the sum of $|c_j|^2$ over their symmetric difference, hence at most $\varepsilon^2$. Completeness gives the limit $p\in M$ and $\|p\|^2=S$.
- [Closed subspaces as ranges of orthogonal projections](../hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): once $j\in F$ we have $\langle e_j,p_F\rangle=c_j$. Continuity gives $x-p\perp e_j$ for every $j$, hence $x-p\perp M$. The resulting orthogonal decomposition identifies $p$ as the projection. Taking norms gives the displayed identity. For any $y\in M$ we have $\|x-y\|^2=\|x-p\|^2+\|p-y\|^2$, proving both minimality and uniqueness.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=58), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §1.2, the countable-support argument preceding (1.16) and Theorem 1.2, (1.18)–(1.20), printed p. 46. The finite Bessel estimate (1.11) is on printed p. 45.
