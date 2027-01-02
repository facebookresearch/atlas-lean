# The reflections $e_k\mapsto e_{n-k}$ of $\ell^2(\mathbb Z)$ tend to $0$ in the weak operator topology

In $H=\ell^2(\mathbb Z;\mathbb C)$ with standard basis $(e_k)_{k\in\mathbb Z}$, let $A_n$ be the bounded operator with $A_ne_k=e_{n-k}$, for $n=1,2,\dots$. Each $A_n$ is a unitary self-adjoint involution, and $\langle y,A_nx\rangle\to0$ as $n\to\infty$ for all $x,y\in H$: $A_n\to0$ in the weak operator topology, although $\|A_nx\|=\|x\|$ for every $n$ and $x$.

## Depends on

- [The sequence space $\ell^2(\mathbb{Z})$](../../operator-theory/spectral-theory/almost-mathieu-operator/ell-two.md)
- [Densely defined Hilbert operators and their adjoints](../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): self-adjointness.
- [Testing weak operator convergence against two vectors](../../operator-theory/bounded-operators/weak-operator-convergence-by-matrix-coefficients/testing-weak-operator-convergence-against-two-ve.md)

## Proof depends on

- [Bilateral Reindex Linear](../../operator-theory/shift-toeplitz-hankel/bilateral-shift-on-l2-z/bilateral-reindex-linear.md): reindexing along the bijection $k\mapsto n-k$ of $\mathbb Z$ is linear.
- [Bilateral Reindex Linear norm](../../operator-theory/shift-toeplitz-hankel/bilateral-shift-on-l2-z/bilateral-reindex-linear-norm.md): it preserves norms.
- [Adjoint of a bounded operator between Hilbert spaces](../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): the defining inner-product identity for the adjoint.
- [An orthonormal sequence tends weakly to $0$](tendsto-apply-at-top-zero.md): for $(e_{n-k})_{n\ge1}$ with $k$ fixed.
- [Norm bounds and dense-set tests for strong and weak operator convergence](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/strong-and-weak-limits-of-bounded-operators.md): the dense-set test, with $\|A_n\|=1$ and the finite linear combinations of the $e_k$.

## Expansion

- Formalize the weak operator convergence of the moving reflections to $0$.

## Sources

- The result is derived here.
