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

- [Closed subspaces as ranges of orthogonal projections](../hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)
- [An orthonormal sequence tends weakly to $0$](tendsto-apply-at-top-zero.md)

## Related topics

- [Banach–Saks theorem for uniformly convex spaces](../../banach-spaces/geometry-of-banach-spaces/banach-saks.md): gives norm convergence of selected Cesàro means in uniformly convex spaces, without orthonormal approximants or the uniform Hilbert-space norm asymptotic above.

## Expansion

A good expansion links:

- Inductive Gram–Schmidt selection from a weakly null sequence of unit vectors: a subsequence whose $j$-th term has projection of norm at most $\theta_j$ onto the span of the earlier ones (no page yet).
- The bound $\|v_j-e_j\|\le2\|P_{j-1}v_j\|$ for the normalised Gram–Schmidt residual $e_j$ (no page yet).
- The Gram-matrix estimate $\bigl|\|\sum_ja_jv_j\|^2-\sum_j|a_j|^2\bigr|\le\|a\|_\infty^2\sum_{i\ne j}|\langle v_i,v_j\rangle|$ (no page yet).
- Projection onto the span of a finite orthonormal family: the residual is orthogonal to the span, with the Pythagorean identity (no page yet).
- [Riesz representation theorem for Hilbert spaces](../riesz-representation-hilbert.md)
- [Cauchy–Schwarz inequality in an inner product space](../inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Closed subspaces as ranges of orthogonal projections](../hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)
- [An orthonormal sequence tends weakly to $0$](tendsto-apply-at-top-zero.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=67), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §1.6, definition (1.49), printed p. 55, for the definition of weak convergence by inner products.

- C. Bessaga and A. Pełczyński, *On bases and unconditional convergence of series in Banach spaces*, Studia Math. 17 (1958), Theorem 3 and its proof, (7)–(10), p. 154. Their summably close block approximation gives the orthonormal approximation here by taking blocks in an orthonormal basis and normalising them.

The simultaneous off-diagonal Gram estimate, the coefficient inequality, the uniform asymptotic for means and the converse are derived here.
