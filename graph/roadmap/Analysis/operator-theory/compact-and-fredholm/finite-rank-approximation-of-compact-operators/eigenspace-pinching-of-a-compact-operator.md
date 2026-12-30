# For a self-adjoint operator on a separable Hilbert space and a compact operator $K$, the eigenspace blocks $\sum_\lambda P_\lambda KP_\lambda$ converge in operator norm to an operator of norm at most $\|K\|$

Let $A$ be a self-adjoint operator, possibly unbounded, on a separable complex Hilbert space $H$, with inner product linear in the second entry. Let $P_A$ be its projection-valued measure, $U(t)=e^{-itA}$ for real $t$, and, for $u\in H$, $\mu_u(B)=\|P_A(B)u\|^2$ the scalar spectral measure of $u$ on Borel $B\subseteq\mathbb R$. For an eigenvalue $\lambda$ of $A$ write $P_\lambda=P_A(\{\lambda\})$. Let $K$ be a compact operator on $H$.

**Lemma.** The eigenvalues of $A$ form a countable set $\sigma_{\rm p}(A)$, the projections $P_\lambda$, $\lambda\in\sigma_{\rm p}(A)$, are mutually orthogonal, and the finite partial sums $\sum_{\lambda\in F}P_\lambda KP_\lambda$ over finite $F\subseteq\sigma_{\rm p}(A)$ converge in operator norm, along the finite subsets ordered by inclusion, to an operator $\mathcal E(K)$ with $\|\mathcal E(K)\|\le\|K\|$. Moreover $\|P_\lambda KP_\lambda\|\to0$ along the cofinite filter on $\sigma_{\rm p}(A)$, and $\mathcal E(K)$ vanishes on the vectors orthogonal to every eigenvector. If $A$ has no eigenvalues, $\mathcal E(K)=0$.

## Depends on

- [Projection-valued measures on a Hilbert space](../../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md), for the operator norm.

## Proof depends on

- [An orthonormal family in a separable space is countable](../../../hilbert-spaces/separable-hilbert-spaces/countable-of-orthonormal.md), for countability of $\sigma_{\rm p}(A)$ through one unit eigenvector per eigenvalue.
- [Projection-valued measures on a Hilbert space](../../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md), for orthogonality of the $P_\lambda$ and the contraction $P_A(F)=\sum_{\lambda\in F}P_\lambda$ for finite $F$.
- [Orthogonal vectors summing to a unit vector](../../../hilbert-spaces/vector-identities-and-inequalities/pythagoras-for-finitely-many-pairwise-orthogonal/sum-norm-sq-eq-one-of-norm-sum-eq-one.md), after rescaling, for the squared norm of a finite sum of orthogonal vectors.
- [Fourier coefficients along an orthonormal family tend to $0$](../../../hilbert-spaces/weak-convergence-of-orthonormal-sequences/tendsto-inner-cofinite-zero.md) and [Riesz representation theorem for Hilbert spaces](../../../hilbert-spaces/riesz-representation-hilbert.md), for orthonormal sequences being weakly null.
- [Compact operators send weakly null sequences to norm null sequences](../complete-continuity-of-compact-operators/tendsto-apply-of-is-compact-operator-of-2.md), for norm-null images of weakly null sequences.
- [The C\*-algebra of bounded operators on a Hilbert space](../../../operator-algebras/representations-and-states/gns-construction/bounded-operators-hilbert-cstar-algebra.md), for completeness of the bounded operators in operator norm.
- [For a self-adjoint operator, a vector orthogonal to every eigenvector has a scalar spectral measure without atoms](vectors-orthogonal-to-all-eigenvectors-have-atom-free-spectral-measures.md), for the vanishing of $P_\lambda$ on vectors orthogonal to every eigenvector.

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
