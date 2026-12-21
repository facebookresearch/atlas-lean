# The norm defect of a weak limit of projections of fixed finite rank

Let $H$ be an infinite-dimensional separable complex Hilbert space and $r\ge1$ a fixed integer. The weak operator limits of sequences of orthogonal projections of rank exactly $r$ are precisely the positive contractions $A$ (that is, $0\le A\le I$) of rank at most $r$. For **every** such sequence $P_n\to A$ weakly, the limiting operator-norm error depends only on $A$ and $r$. Let $a_1,\ldots,a_r$ be the nonzero eigenvalues of $A$ counted with multiplicity, padded with zeros to length $r$. Then

$$
 \lim_{n\to\infty}\|P_n-A\|=\max_{1\le j\le r}\frac{1-a_j+\sqrt{(1-a_j)(1+3a_j)}}{2}.
$$

In particular a drop of rank gives limiting norm error one. Strong operator convergence occurs exactly when $A$ is itself a projection; convergence in operator norm occurs exactly when $A$ is a projection of rank $r$. Here weak convergence means convergence of every matrix coefficient, and strong convergence means norm convergence on every fixed input vector.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md): $H$ is a complex Hilbert space of infinite dimension.
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): $H$ is separable.
- [Eigenvalues and eigenvectors](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md): the $a_j$ are the nonzero eigenvalues of $A$, counted with multiplicity.
- [Orthogonal projection](../../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md): $P_n=P_n^*=P_n^2$ and its rank is the dimension of its range.
- [Positive operator on a real or complex inner product space](../../bounded-operators/positive-operator-hilbert.md): $0\le A\le I$ means that $A$ is self-adjoint with quadratic forms between zero and the squared norm.
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): the error on the left is the supremum over the unit ball, not the error for any particular fixed vector.

## Proof depends on

- [Fourier coefficients along an orthonormal sequence tend to $0$](../../../hilbert-spaces/weak-convergence-of-orthonormal-sequences/tendsto-inner-at-top-zero.md)
- [Spectral theorem for normal matrices](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md)
- [Weyl's perturbation inequality](../../eigenvalue-inequalities/weyl-s-eigenvalue-inequalities/weyl-eigenvalue-perturbation-le.md)

## Expansion

A good expansion links:

- Spectral theorem for a self-adjoint operator of finite rank: an expansion in finitely many orthonormal eigenvectors with nonzero real eigenvalues.
- Weak operator limits of orthogonal projections of rank $r$ are positive contractions of rank at most $r$.
- On an infinite-dimensional Hilbert space, every positive contraction of rank at most $r$ is a weak operator limit of orthogonal projections of rank exactly $r$.
- Exact norm of $P-EPE$ for an orthogonal projection $P$ of rank $r$ and the projection $E$ onto an $r$-dimensional subspace $F$: the maximum of the displayed function over the eigenvalues of $EPE$ on $F$.
- Strong convergence of projections to $A$ holds exactly when $A=A^2$, through $\|(P_n-A)x\|^2\to\langle(A-A^2)x,x\rangle$.
- An operator on a complex Hilbert space whose quadratic form vanishes is zero (polarization).
- [Operator norm of a direct sum is the maximum of the norms](../../bounded-operators/adjoints-projections-and-block-operators/direct-sums-of-operators/norm-prod-map.md)
- [Operator norm is at most the Hilbert–Schmidt norm](../../compact-and-fredholm/hilbert-schmidt-operators/norm-hs-operator-le.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=69), AMS Graduate Studies in Mathematics 157 (2014), §1.6, for weak and strong convergence of operators (weak operator convergence: (1.51), printed p. 57).

- P. R. Halmos, *A Hilbert Space Problem Book*, 2nd ed., Springer (1982), introduction to Problem 115, p. 62, Solution 115, p. 250, and Solution 225, p. 324: weak convergence to a projection gives strong convergence, and the projections are strongly closed.

The fixed-rank characterization of weak sequential limits and the quantitative norm-defect conclusions are derived here.
