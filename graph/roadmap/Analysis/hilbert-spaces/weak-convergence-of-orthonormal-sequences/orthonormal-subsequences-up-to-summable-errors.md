# Weak convergence of unit vectors characterized by orthonormal subsequence approximation

Let $(u_n)$ be a sequence of unit vectors in a real or complex Hilbert space. It tends weakly to zero (in the weak topology; equivalently, $\langle h,u_n\rangle\to0$ for every vector $h$) if and only if every subsequence has a further subsequence $(v_j)_{j\ge1}$ and an orthonormal sequence $(e_j)_{j\ge1}$ with $\sum_j\|v_j-e_j\|<\infty$.

In the weakly null case the selection can meet **both** of the following budgets. Given any positive summable tolerances $(\eta_j)$ and any $\delta>0$, one can choose the further subsequence $(v_j)$ within any prescribed subsequence, together with $(e_j)$, so that $\|v_j-e_j\|\le\eta_j$ for every $j$ and

$$
 \sum_{i\ne j}|\langle v_i,v_j\rangle|\le\delta.
$$

Consequently every finitely supported family $(a_j)$ of scalars satisfies, with $\|a\|_\infty=\max_j|a_j|$,

$$
 \left|\left\|\sum_j a_jv_j\right\|^2-\sum_j|a_j|^2\right|\le\delta\,\|a\|_\infty^2.
$$

In particular $\sqrt N$ times the norm of the mean of any $N$ distinct selected vectors tends to one as $N\to\infty$, uniformly in the chosen indices, even when the vectors are independently multiplied by scalars of modulus one.

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Weak convergence gives convergence under every functional](../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/forall-tendsto-of-tendsto-weak-space.md)
- [Convergence under every functional gives weak convergence](../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/tendsto-weak-space-of-forall-tendsto.md)

## Proof depends on

- [Countable coefficient support and projection onto an orthonormal span](../orthogonal-systems-and-general-orthogonal-series/countable-coefficients-and-the-closed-span-projection.md): the projection onto the span of finitely many orthonormal vectors $e_1,\dots,e_{j-1}$ is $x\mapsto\sum_{i<j}\langle e_i,x\rangle e_i$, its residual is orthogonal to the span, and $\|x\|^2=\sum_{i<j}|\langle e_i,x\rangle|^2+\|x-Px\|^2$; for real spaces the same by Mathlib (`Submodule.sub_starProjection_mem_orthogonal`, `Submodule.starProjection_orthogonal_val`, `norm_sq_eq_add_norm_sq_projection`, `OrthonormalBasis.starProjection_eq_sum_rankOne`, `OrthonormalBasis.sum_sq_norm_inner_right`).
- [Closed subspaces as ranges of orthogonal projections](../hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): orthogonal projections onto closed subspaces; a finite-dimensional subspace is complete, hence closed (Mathlib, `FiniteDimensional.completeSpace`, `Submodule.HasOrthogonalProjection.ofCompleteSpace`).
- [The normalized residual of a nearly orthogonal unit vector is close to it](../orthogonal-systems-and-general-orthogonal-series/normalized-residual-close-to-a-nearly-orthogonal-unit-vector.md): the normalized residual $e_j$ of $v_j$ satisfies $\|v_j-e_j\|\le2\|P_{j-1}v_j\|$.
- [A Gram estimate for linear combinations of unit vectors](../orthogonal-systems-and-general-orthogonal-series/gram-estimate-for-combinations-of-unit-vectors.md): the coefficient inequality from the off-diagonal Gram sum.
- Normalized Gram–Schmidt vectors of a linearly independent family are orthonormal and span the same spaces (Mathlib, `InnerProductSpace.gramSchmidtNormed_orthonormal`, `InnerProductSpace.span_gramSchmidt`).
- [Fourier coefficients along an orthonormal sequence tend to $0$](tendsto-inner-at-top-zero.md): $\langle e_j,h\rangle\to0$ for an orthonormal sequence $(e_j)$ and every $h$, for the converse.
- [Cauchy–Schwarz inequality in an inner product space](../inner-product-spaces-and-their-completions/cauchy-schwarz.md): $|\langle h,v_j-e_j\rangle|\le\|h\|\,\|v_j-e_j\|$.
- [Riesz representation theorem for Hilbert spaces](../riesz-representation-hilbert.md): bounded functionals are inner products, so weak convergence is convergence of all $\langle h,u_n\rangle$.
- Selection: finitely many sequences tending to $0$ are eventually all below given positive bounds (Mathlib, `Filter.Tendsto.eventually_lt_const`, `Filter.eventually_all_finset`, `Filter.eventually_atTop`).
- Off-diagonal sum: $|\langle v_j,v_i\rangle|=|\langle v_i,v_j\rangle|$ by conjugate symmetry (Mathlib, `inner_conj_symm`, `RCLike.norm_conj`), so every finite partial sum of the off-diagonal terms is at most twice the corresponding sum over $i<j$, bounded by a geometric series: $\sum_{j\ge1}2^{-j}=1$, the series $\sum_{j\ge0}2^{-j}=2$ minus its first term (Mathlib, `summable_geometric_two`, `tsum_geometric_two`, `Summable.tsum_eq_zero_add`); a finite sum of nonnegative terms of a summable series is at most its sum, which bounds the finitely supported Gram sums (Mathlib, `Summable.sum_le_tsum`), and the approximation errors $\|v_j-e_j\|\le\eta_j$ are summable by comparison (Mathlib, `Summable.of_nonneg_of_le`); a series with nonnegative terms and bounded partial sums is summable, with sum at most the bound (Mathlib, `summable_of_sum_le`, `Real.tsum_le_of_sum_le`).
- Means: for $X=N\|\mathrm{mean}\|^2\ge0$ one has $|\sqrt X-1|=|X-1|/(\sqrt X+1)\le|X-1|\le\delta/N$, a bound independent of the chosen indices and phases, so $\sqrt N\,\|\mathrm{mean}\|\to1$ uniformly (plain text; Mathlib, `Real.sqrt_nonneg`, `Real.sq_sqrt`).
- Converse: $|\langle h,v_j\rangle|\le|\langle h,e_j\rangle|+|\langle h,v_j-e_j\rangle|$, with $\langle e_j,h\rangle=\overline{\langle h,e_j\rangle}$ of the same modulus (Mathlib, `inner_add_right`, `norm_add_le`, `inner_conj_symm`); the terms of a summable series tend to $0$ (Mathlib, `Summable.tendsto_atTop_zero`).

## Related topics

- [Banach–Saks theorem for uniformly convex spaces](../../banach-spaces/geometry-of-banach-spaces/banach-saks.md): gives norm convergence of selected Cesàro means in uniformly convex spaces, without orthonormal approximants or the uniform Hilbert-space norm asymptotic above.

## Expansion

- Formalize the statement, derived here.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=67), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §1.6, definition (1.49), printed p. 55, for the definition of weak convergence by inner products.

- C. Bessaga and A. Pełczyński, *On bases and unconditional convergence of series in Banach spaces*, Studia Math. 17 (1958), Theorem 3 and its proof, (7)–(10), p. 154. Their summably close block approximation gives the orthonormal approximation here by taking blocks in an orthonormal basis and normalising them.

The simultaneous off-diagonal Gram estimate, the coefficient inequality, the uniform asymptotic for means and the converse are derived here.
