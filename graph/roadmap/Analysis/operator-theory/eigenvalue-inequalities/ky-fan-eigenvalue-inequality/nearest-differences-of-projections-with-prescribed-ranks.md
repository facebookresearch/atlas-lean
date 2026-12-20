# Nearest differences of projections with prescribed ranks

Let $A$ be an $n\times n$ Hermitian complex matrix, $n\ge1$, with eigenvalues $a_1\le\cdots\le a_n$ counted with multiplicity. Seek a nearest difference $P-Q$, where $P,Q$ are orthogonal projections of prescribed ranks $p,q\in\{0,\ldots,n\}$. The order of subtraction and the ranks matter. One explicit difference is optimal **simultaneously for every unitarily invariant matrix norm**. A norm $\|\cdot\|$ on $n\times n$ complex matrices is unitarily invariant when $\|UXV\|=\|X\|$ for all unitary $U,V$. The Frobenius norm is $\|X\|_F=\bigl(\sum_{i,j}|X_{ij}|^2\bigr)^{1/2}$, the square root of the sum of the squared singular values of $X$.

Put $l=(q-p)_+$, $h=(p-q)_+$, $k=\min(p,q,n-p,n-q)$ and $z=n-l-h-2k$. Form an increasing list $b^*$ of length $n$:

$$\underbrace{-1,\ldots,-1}_{l},\quad -t_1,\ldots,-t_k,\quad \underbrace{0,\ldots,0}_{z},\quad t_k,\ldots,t_1,\quad \underbrace{1,\ldots,1}_{h},\qquad t_i=\min\!\left(1,\frac{a_{n-h-i+1}-a_{l+i}}{2}\right).$$

Empty blocks are omitted. In an orthonormal eigenbasis of $A$ in increasing order put $S_* = \operatorname{diag}(b^*)$. There exist projections of the prescribed ranks with $S_*=P-Q$. For every feasible difference $S$, the vector $(|a_i-b_i^*|)_i$ is weakly majorized by the singular values of $A-S$: for each $1\le j\le n$ the sum of its $j$ largest entries is no larger than the sum of the $j$ largest singular values of $A-S$. Thus the minimum in any unitarily invariant norm is exactly the norm of the diagonal residual $\operatorname{diag}(a_i-b_i^*)$.

**All Frobenius minimizers** arise from this construction, allowing arbitrary choices of orthonormal basis inside each equal-eigenvalue space of $A$. In particular strict ordering of the $a_i$ gives a unique minimizing *difference*, though generally not a unique pair of factors. The characterization of *all* minimizers is for the Frobenius norm; only simultaneous attainment of the minimum is asserted for the other norms.

## Depends on

- [Orthogonal projection](../../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md): $P$ and $Q$ are orthogonal projections, that is, self-adjoint idempotents.
- [Singular value decomposition of a complex matrix](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/complex-singular-value-decomposition.md): gives the singular values of $A-S$ in the weak-majorization statement and in the Frobenius norm.
- [Prefix sum of a finite real sequence](eig-pref-sum.md): the sum of the first $j$ entries after sorting the list in decreasing order, used in the weak-majorization comparison.

## Proof depends on

- [Closed subspaces as ranges of orthogonal projections](../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)
- [Lidskii's inequality](../../../../LinearAlgebra/positive-definite-matrices/trace-and-eigenvalue-inequalities/lidskii-s-eigenvalue-inequality/lidskii-inequality.md)

## Expansion

A good expansion links:

- a page on the possible spectra of a difference $P-Q$ of orthogonal projections of ranks $p,q$, through the companion $P+Q-I$;
- a page on the equality of rank and trace for an orthogonal projection on a finite-dimensional space (Teschl, Problem 6.10, printed p. 169);
- a page on eigenvalue order under comparison of self-adjoint matrices, $X\le Y$ giving $\lambda_i(X)\le\lambda_i(Y)$ (Teschl, §4.4, Corollary 4.13, printed p. 141);
- a page on the weak majorization of the ordered eigenvalue differences of two Hermitian matrices by the singular values of their difference;
- a page on Ky Fan's dominance theorem: weak majorization of singular values gives the inequality in every unitarily invariant norm;
- a page on simultaneous diagonalization of commuting Hermitian matrices.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=62), AMS Graduate Studies in Mathematics 157 (2014), §1.3, (1.29), printed p. 50, for the self-adjointness and idempotence of orthogonal projections. The main result is derived here.
