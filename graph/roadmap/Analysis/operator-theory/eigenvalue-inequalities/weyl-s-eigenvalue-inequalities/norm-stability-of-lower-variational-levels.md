# Operator-norm stability of the lower variational levels

Let $A$ and $A_n$ ($n\ge1$) be bounded self-adjoint operators on the same separable complex Hilbert space $H$. For a positive integer $k\le\dim H$, let $E_k(T)$ be the $k$th eigenvalue of $T$ strictly below the bottom of its essential spectrum, listed in increasing order with multiplicities. If fewer than $k$ such eigenvalues exist, use the bottom of the essential spectrum instead. In finite dimension list all the eigenvalues with multiplicities. If $A_n\to A$ in operator norm, then

$$E_k(A_n)\to E_k(A),$$

even when the limiting level is the essential threshold rather than an isolated eigenvalue.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): the perturbation is measured in the norm on bounded linear maps, not in the strong operator topology.
- [Singular sequences and the essential spectrum of a self-adjoint operator](../../spectral-theory/spectrum-of-self-adjoint-operators/singular-sequences.md): the essential spectrum, whose bottom is the threshold in the definition of $E_k$; for a bounded self-adjoint operator it is the spectrum minus the isolated eigenvalues of finite multiplicity.
- [Eigenspace of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md): a discrete eigenvalue contributes the dimension of its eigenspace to the count.

## Proof depends on

- [Projection-valued measures on a Hilbert space](../../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md): $P_T(( -\infty,t))$ denotes the orthogonal spectral projection onto energies strictly below $t$.
- [Spectral theorem for bounded self-adjoint operators, multiplication form](../../spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/bounded-self-adjoint-spectral-multiplica.md): in spectral coordinates the projection below $t$ is multiplication by an indicator. Set $c=\inf\{t:\dim\operatorname{Ran}P_T((-\infty,t))\ge k\}$. The set is nonempty and bounded below because $T$ is bounded and $k\le\dim H$. If $t<c$, any $k$-dimensional trial space has a unit vector orthogonal to the lower spectral range (the projection has rank less than $k$). Its expectation is at least $t$. If $t>c$, choose a $k$-dimensional space inside the lower spectral range; every unit vector there has expectation at most $t$. Letting $t$ approach $c$ from both sides proves that $c$ equals the infimum over $k$-dimensional spaces of the supremum of the unit-vector expectations.
- [Singular sequences and the essential spectrum](../../spectral-theory/spectrum-of-self-adjoint-operators/mem-essential-spectrum-tfae.md): below the bottom of the essential spectrum the spectral points are isolated eigenvalues of finite multiplicity. For every $t$ strictly below that bottom there are finitely many at or below $t$: an infinite bounded collection would have a spectral accumulation point there. The projection counts precisely these eigenspaces below its cutoff. If the essential spectrum is nonempty, every cutoff strictly above its bottom has infinite-rank lower projection. Otherwise the restriction to that lower range would be finite dimensional and its orthogonal complement would have spectrum above or at the cutoff, making the bottom point isolated of finite multiplicity. Thus $c=E_k(T)$, also when the count first reaches $k$ at the threshold in the sense of this infimum. In finite dimension the same rank characterization simply orders all eigenvalues.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): with $\varepsilon_n=\|A_n-A\|$, each unit vector $x$ satisfies $|\langle x,A_nx\rangle-\langle x,Ax\rangle|\le\varepsilon_n$, so $A-\varepsilon_n\le A_n\le A+\varepsilon_n$ as forms (the order bounds of the hint to Problem 4.12). The variational formula is monotone in the form and moves by $s$ when $T$ is replaced by $T+s$ for a real constant $s$, so $E_k(A_n)$ is squeezed between $E_k(A)-\varepsilon_n$ and $E_k(A)+\varepsilon_n$, and $\varepsilon_n\to0$.

## Related topics

- [Weyl's perturbation inequality](weyl-eigenvalue-perturbation-le.md): an explicit bound for finite Hermitian matrices, indexed in decreasing order; it gives this convergence in finite dimension after reversing the list.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=153), AMS Graduate Studies in Mathematics 157 (2014), §4.4. Norm continuity of the levels is posed as an exercise in Problem 4.12, printed p. 141; the level convention, ordering and variational principles appear in (4.37)–(4.43), pp. 140–141.
