# Bounded operators on an infinite-dimensional separable Hilbert space are not norm separable

Let $H$ be an infinite-dimensional separable complex Hilbert space. The space $\mathcal B(H)$ of bounded linear operators $H\to H$, with distance $d(S,T)=\|S-T\|$ given by the operator norm, has no countable dense subset.

## Depends on

- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): separability of the underlying Hilbert space and separability of the operator space refer to their respective norm topologies.
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): the operator norm measures uniform size over the closed unit ball of the domain.

## Proof depends on

- [An infinite-dimensional separable Hilbert space admits a Hilbert basis indexed by $\mathbb{N}$](exists-hilbert-basis-nat.md): fix an orthonormal basis $(e_n)$ indexed by the natural numbers. For any proposed nonempty countable dense family list its operators as $T_n$, repeating terms if it is finite. Write $a_n=\operatorname{Re}\langle e_n,T_ne_n\rangle$. Choose the set $I=\{n:a_n\le1/2\}$.
- [Closed subspaces as ranges of orthogonal projections](../hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): let $P$ be the orthogonal projection onto the closed span of the $e_n$ with $n\in I$. Then $Pe_n=e_n$ for $n\in I$. For $n\notin I$, orthogonality to every spanning vector, and continuity of the inner product, put $e_n$ in the kernel of $P$. Thus the real diagonal entry of $P$ at $e_n$ differs from $a_n$ by at least $1/2$ in either case.
- [Cauchy–Schwarz inequality in an inner product space](../inner-product-spaces-and-their-completions/cauchy-schwarz.md): for unit $e_n$ one has $|\operatorname{Re}\langle e_n,(P-T_n)e_n\rangle|\le\|(P-T_n)e_n\|\le\|P-T_n\|$. The open ball of radius $1/2$ centered at $P$ therefore misses every operator on the list, contradicting density.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=61), AMS Graduate Studies in Mathematics 157 (2014), §1.2. Nonseparability of the bounded operators is posed as an exercise in Problem 1.3, printed p. 49, following the separability convention on p. 48. For orthogonal projection onto a closed subspace see §1.3, Theorem 1.7 and its discussion, pp. 49–50.
