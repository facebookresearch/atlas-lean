# A self-adjoint type(B) compact-resolvent family has a global form-holomorphic eigensystem

Let $I$ be a nonempty open real interval contained in a connected open set $U\subset\mathbb C$. Let $H$ be a nonzero complex Hilbert space and $q_z$ a type(a) form family on $U$, with common dense form domain, Hermitian for every $z\in I$. Let $A(z)$ be its associated type(B) operator, and assume compact resolvent at one $z_*\in U$. Fix $t_0\in I$ and the complete form space $Q_0$ at $t_0$.

There is a finite or countably infinite index set $J$ and, for every $j\in J$, an open set $V_j$ with $I\subset V_j\subset U$ and holomorphic functions $\lambda_j:V_j\to\mathbb C$ and $\phi_j:V_j\to Q_0$, the latter in the form norm. For all $z\in V_j$, $\phi_j(z)\in D(A(z))$ and $A(z)\phi_j(z)=\lambda_j(z)\phi_j(z)$. For every real $x\in I$ the vectors $\phi_j(x)$ form a complete orthonormal basis of $H$, and the real numbers $\lambda_j(x)$ list all eigenvalues of $A(x)$ with their multiplicities. The indexing is not an ordering by eigenvalue size, and no common complex neighborhood for all $j$ is asserted.

## Proof sketch

At $t_0$, use the compact-resolvent eigenspace decomposition and, for each isolated eigenvalue, the local Rellich eigenvalues with their repetitions. Continue one copy of each distinct scalar germ globally. Keep its repeated copies by taking a form-holomorphic frame of its persistent projection with the correct rank. The set of initial eigenspaces is finite or countable, and each initial eigenspace is finite dimensional.

At any $x\in I$, every local scalar germ of every finite eigenvalue cluster continues back to $t_0$, so occurs among the chosen global branches. Uniqueness of scalar continuation identifies equal germs and prevents two distinct global branches from becoming the same germ. In a finite cluster the persistent projections partition the full eigenspace at a crossing, with orthogonal ranges. Thus the assembled vectors span every eigenspace at $x$, with the correct multiplicity. The fixed-parameter compact-resolvent decomposition gives completeness in $H$. Each frame has its own complex neighborhood, which is sufficient for the asserted eigensystem.

## Depends on

- [Associated operator families of type(B)](../form-holomorphic-families/holomorphic-operator-family-type-b.md)
- [Closedness is completeness of the form space](../sectorial-form-foundations/closed-sectorial-form-hilbert-space.md)

## Proof depends on

- [A semibounded self-adjoint operator with compact resolvent has a complete eigenspace decomposition](compact-resolvent-eigenspace-decomposition.md)
- [Compact resolvent is constant in a type(B) family](../form-perturbation-applications/type-b-compact-resolvent-constancy.md)
- [Self-adjoint representation of a closed semibounded form](../../self-adjoint-perturbation/semibounded-form-representation.md)
- [Every type(B) eigenvalue germ continues along the whole real interval](type-b-global-eigenvalue-continuation.md)
- [A global type(B) eigenvalue branch has a persistent finite-rank projection](type-b-persistent-eigenbranch-projection.md)
- [A persistent type(B) eigenbranch has a global form-holomorphic orthonormal frame](type-b-global-form-valued-branch-frame.md)
- [Finite type(B) spectral clusters have form-valued analytic eigenframes](type-b-form-valued-rellich-eigenpairs.md)
- [The Riesz projection separates the operator spectra](../riesz-projections-and-eigenvalue-variation/riesz-spectral-decomposition.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Sources

- Tosio Kato, [Perturbation Theory for Linear Operators](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), corrected second edition, Springer, 1995 reprint, VII Remark 4.22, p.408, transferring VII Theorem 3.9, pp.392–393, to type(B). VII Remark 3.10, p.393, distinguishes individual complex neighborhoods from a simultaneous one. The fixed-form-norm conclusion is the lift furnished by VII §4.2, (4.6) and (4.10), pp.396–397; completeness uses V §3.8, Problem 3.27 and (3.33), p.277.
