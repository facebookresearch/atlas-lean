# Compact left factors detect normality of a strong limit of normal operators

Suppose bounded normal operators $T_n$ on a separable complex Hilbert space converge strongly to a bounded operator $T$: $T_nx\to Tx$ in norm for every $x$. Then the following conditions are equivalent:

1. $T$ is normal.
2. $T_n^*x\to T^*x$ in norm for every $x$.
3. $\|K(T_n-T)\|\to0$ for every compact operator $K$.
4. The norm limit in (3) holds for every orthogonal projection onto a one-dimensional subspace.

Here the compact operator acts **after** the strongly convergent operators. Even if all $T_n$ are unitary, (3) need not hold when the limit is not normal.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) and [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): the complex Hilbert space has a countable dense subset.
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md) and [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): the norm is the supremum on the unit ball; normality means $T^*T=TT^*$, and unitarity means $T^*T=TT^*=I$.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): $K$ is compact if the image of the unit ball under $K$ has compact closure in the norm topology.

## Proof depends on

- [Adjoint limits for strongly convergent normal operators](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/adjoint-limits-for-strongly-convergent-normal-operators.md): gives strong convergence of the adjoints for normal operators with normal limit.
- [Orthogonal projection onto the line of a unit vector](../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md): for $P_u$ projecting onto a unit vector $u$, the operator $P_u(T_n-T)$ sends $x$ to $u\langle (T_n^*-T^*)u,x\rangle$ in the convention linear in the second entry. Its norm is exactly $\|(T_n^*-T^*)u\|$ by Cauchy–Schwarz and evaluation on the normalized vector when nonzero. This gives (4) iff (2); the zero space is immediate.
- [Uniform boundedness principle (Banach–Steinhaus theorem)](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/uniform-boundedness-principle.md): strong convergence gives $M=\sup_n\|T_n-T\|<\infty$. Conversely, (2) and the normality of each $T_n$ give $\|T^*x\|=\lim\|T_n^*x\|=\lim\|T_nx\|=\|Tx\|$ for every $x$; the self-adjoint difference $T^*T-TT^*$ then has zero quadratic form and vanishes by complex polarization.
- [Compact operators are norm limits of finite-rank operators](../finite-rank-approximation-of-compact-operators/exists-tendsto-finite-rank-approx.md): given (2), a finite-rank left factor $F$ is a finite sum of maps $x\mapsto v_j\langle w_j,x\rangle$ (expand its output in an orthonormal basis for its range and take adjoints for the coefficients). Thus $\|F(T_n-T)\|\le\sum_j\|v_j\|\|(T_n^*-T^*)w_j\|\to0$. Approximate $K$ by such $F$ in norm; the remaining error is at most $M\|K-F\|$. This gives (3). By [Finite-rank operators are compact](../../spectral-theory/spectrum-of-finite-rank-operators/is-compact-operator-of-finite-dimensiona.md), (3) applies in particular to every projection in (4).
- [Adjoint of the unilateral shift](../../shift-toeplitz-hankel/unilateral-shift/adjoint-shift-clm.md): on $\ell^2(\{0,1,\dots\})$, let $T_n$ cycle $e_0\mapsto e_1\mapsto\cdots\mapsto e_n\mapsto e_0$ and fix all later coordinates. These unitaries eventually agree with the forward shift $S$ on every finitely supported input and converge strongly to it by density and the bound $\|T_n-S\|\le2$. But $T_n^*e_0=e_n$ whereas $S^*e_0=0$, so $\|P_{e_0}(T_n-S)\|=1$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=69), AMS Graduate Studies in Mathematics 157 (2014), §1.6, (1.54)–(1.55) and the following discussion, printed p. 57; §6.2, Lemma 6.9 and the side-of-composition remark and shift example, pp. 162–163. Page 57 assumes normality of both the sequence and its limit for strong adjoint convergence. The compact-left equivalences and the finite-cycle unitary witness above are deductions distinguishing the role of the limit.
