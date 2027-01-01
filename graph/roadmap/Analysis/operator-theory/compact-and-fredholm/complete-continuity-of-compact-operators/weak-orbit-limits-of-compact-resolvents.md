# Weak orbit limits of compact resolvents

Fix a densely defined self-adjoint operator $A$ with compact resolvent on a separable infinite-dimensional complex Hilbert space $H$. List its distinct eigenvalues $\lambda_j$, with finite multiplicities $m_j$ and orthogonal projections $P_j$, in an order with $|\lambda_j|\to\infty$. Write $R(z)=(A-zI)^{-1}$ for $z\notin\mathbb R$. Conjugate by a **single sequence** of unitaries: $R_n(z)=U_n^*R(z)U_n$. Joint weak convergence means convergence of every matrix element at every nonreal $z$; the candidate limit is not assumed to be a resolvent.

Exactly the following families occur as joint weak limits:

$$B(z)=\sum_j \frac{E_j}{\lambda_j-z},\qquad E_j\ge0,\quad \operatorname{rank}E_j\le m_j,\quad \sum_j E_j\le I.$$

The last condition means every finite partial sum is at most $I$; the positive series has a strong limit. Each $E_j$ is uniquely determined by the family. We use the coefficient of $(\lambda_j-z)^{-1}$, so the complex residue in the variable $z$ has the opposite sign. The remaining operator $E_\infty=I-\sum_j E_j$ records mass lost at infinity. Weak limits need not give orthogonal projections even at finite levels.

For **any sequence already converging jointly weakly** to such a family:

- Convergence is strong at one nonreal shift if and only if every $E_j$ is an orthogonal projection. Then the projections are mutually orthogonal and convergence is strong at all nonreal shifts.
- Convergence is in operator norm at one nonreal shift if and only if every $E_j$ is an orthogonal projection of rank exactly $m_j$. Then it is in norm at all nonreal shifts. Even in this case $E_\infty$ can be nonzero.
- $B$ is the resolvent family of a densely defined self-adjoint operator **on all of $H$** if and only if the $E_j$ are projections and $E_\infty=0$. With projection coefficients but $E_\infty\ne0$, it is a resolvent on the active subspace extended by zero on its orthogonal complement. With a nonprojection coefficient it is not even such an extended resolvent.

Thus rank loss at a finite eigenvalue and a missing subspace at infinity are different phenomena. Shift independence above is for the strong and norm tests given joint weak convergence; it is not an assertion that one weak matrix-valued reading recovers the family.

## Depends on

- [Projection-valued measures on a Hilbert space](../../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md): the spectral projections of the original self-adjoint operator sum strongly to the identity. In a projection-valued measure disjoint spectral sets have orthogonal projections. In the proposed limit formula the $E_j$ initially need only be positive operators, so that probability conservation includes $E_\infty$ and projection-valuedness is a conclusion to be tested. Weak operator convergence tests $\langle y,R_n(z)x\rangle$ for every $x,y$; strong convergence tests norm convergence on each $x$. Inner products are linear in the second variable.

## Proof depends on

- [Spectral theorem for compact normal operators](../../spectral-theory/compact-normal-hilbert-basis.md): the eigenspace decomposition of $A$ through its compact resolvent.
- [Complete continuity of compact operators](tendsto-apply-of-is-compact-operator-of.md): passage to weak limits of the conjugated resolvents along weakly convergent unitaries.

## Expansion

A good expansion links pages for:

- Densely defined self-adjoint operators with compact resolvent, their eigenvalues of finite multiplicity with $|\lambda_j|\to\infty$, and the expansion $R(z)=\sum_j P_j/(\lambda_j-z)$.
- Sequential compactness of the closed unit ball of bounded operators on a separable Hilbert space in the weak operator topology.
- Every contraction on a separable infinite-dimensional Hilbert space is a weak operator limit of unitaries.
- Weak convergence together with convergence of norms implies norm convergence in a Hilbert space.
- Riesz projections of a normal operator as contour integrals of its resolvent, and their norm continuity.
- Two orthogonal projections at distance less than one have the same rank.
- Self-adjointness and resolvent of a diagonal operator with real eigenvalues, and the first resolvent formula, Teschl (2.84), printed p. 85.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=193), AMS Graduate Studies in Mathematics 157 (2014), §6.6, Lemma 6.37, printed p. 181: weak convergence at a nonreal shift to the resolvent of a self-adjoint operator implies strong convergence there. Section 2.4, (2.84), printed p. 85, gives the resolvent identity. The main result is derived here.
