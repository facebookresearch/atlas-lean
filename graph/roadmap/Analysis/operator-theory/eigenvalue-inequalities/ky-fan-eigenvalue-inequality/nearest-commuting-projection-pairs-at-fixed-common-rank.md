# Nearest commuting projection pairs at fixed common rank

Let $P,Q$ be rank-$n$ orthogonal projections on $\mathbb C^{2n}$, $n\ge1$. Let $0\le\theta_1\le\cdots\le\theta_n\le\pi/2$ be the principal angles of their ranges, counted with multiplicity: the numbers $\cos\theta_i$ are the singular values of the matrix of inner products between orthonormal bases of the two ranges. Fix positive weights $a,b$. For each $0\le k\le n$ minimize

$$E_k=\min_{P',Q'}\big(a\|P-P'\|_{HS}^2+b\|Q-Q'\|_{HS}^2\big)$$

over commuting orthogonal projections $P',Q'$, both of rank $n$, whose ranges intersect in dimension $k$. The input projections need not commute. Set

$$h_\pm(\theta)=\sqrt{a^2+b^2\mathbin{\pm}2ab\cos(2\theta)}.$$

Then the minimum, including $k=0,n$, is

$$E_k=n(a+b)-\sum_{i=1}^k h_+(\theta_i)-\sum_{i=k+1}^n h_-(\theta_i).$$

Principal planes: choose orthonormal bases $e_1,\ldots,e_n$ of $\operatorname{ran}P$ and $g_1,\ldots,g_n$ of $\ker P$ such that the vectors $\cos\theta_i\,e_i+\sin\theta_i\,g_i$, $1\le i\le n$, form an orthonormal basis of $\operatorname{ran}Q$; the principal planes are the mutually orthogonal planes $\Pi_i=\operatorname{span}(e_i,g_i)$, each mapped to itself by $P$ and by $Q$. For any such choice, the minimum is attained by a pair that agrees on the first $k$ principal planes $\Pi_1,\ldots,\Pi_k$ (one common line on each) and selects opposite (orthogonal) lines on all remaining planes.

## Depends on

- [Squared Hilbert–Schmidt norm of a matrix](../../compact-and-fredholm/hilbert-schmidt-operators/hs-norm-sq.md): the cost uses the sum of squared matrix entries in an orthonormal basis, equivalently $\|M\|_{HS}^2=\operatorname{tr}(M^*M)$. There is no normalization by dimension. In particular two orthogonal rank-one projections onto orthogonal lines have squared distance two.

## Proof depends on

- [Singular value decomposition of a complex matrix](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/complex-singular-value-decomposition.md): applied to the matrix of inner products between orthonormal bases of the two ranges, it gives the principal angles and the principal planes that reduce both projections.

## Expansion

- Reduction of a pair of rank-$n$ projections on $\mathbb C^{2n}$ to $2\times2$ blocks on the principal planes.
- The complex Hermitian form of Ky Fan's maximum principle: for Hermitian $D$ and an orthogonal projection $J$ of rank $m$, $\operatorname{tr}(JD)$ is at most the sum of the $m$ largest eigenvalues of $D$. The linked [Ky Fan maximum principle (upper bound)](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/ky-fan-s-trace-maximum-principle/trace-le-sum-eigenvalues.md) is the real symmetric case.
- For positive semidefinite $M$ and an orthogonal projection $J$, $\operatorname{tr}(JM)\ge0$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=62), AMS Graduate Studies in Mathematics 157 (2014), (1.29), printed p. 50, for the orthogonal projection convention, and Lemma 6.15, (6.28), printed pp. 167–168, for computing the trace in an orthonormal basis. The rank–trace identity for an orthogonal projection is posed as an exercise in Problem 6.10, printed p. 169; only its finite-dimensional case is used here.

The main result is derived here.
