# Lax equivalence theorem

Let $\{S_k\}$ be a linear scheme that is consistent with a well-posed linear initial value problem $\{E(t)\}_{0 \le t \le T}$ on a Banach space $\mathcal B$, in the sense of [consistency, stability and convergence of a linear scheme](lax-richtmyer-consistency-stability-and-convergence.md).

1. The scheme is convergent if and only if it is stable.
2. If it is stable and consistent of order $p$, then for every $u_0 \in \mathcal D$ the error is $\|S_k^n u_0 - E(nk)u_0\| = O(k^p)$ as $k \to 0$, uniformly for $0 \le nk \le T$.

For stability implies convergence, write $S_k^n u_0 - E(nk)u_0 = \sum_{m=0}^{n-1} S_k^{n-1-m}\bigl(S_k E(mk) - E((m+1)k)\bigr)u_0$, bound each term with stability and consistency for $u_0 \in \mathcal D$ (there are $n \le T/k$ terms, each of norm at most $C$ times the local error), which also gives part 2, with the explicit bound $C\,K(u_0)\,T\,k^p$ when the local error is at most $K(u_0)\,k^{p+1}$ for $0 < k < \tau$, and extend to all $u_0$ by density, using the uniform bounds on $S_k^n$ and $E(t)$ and the continuity of $t \mapsto E(t)u_0$. When $n_j k_j \to t$ with $n_j k_j > T$ (possible only for $t = T$), split $n_j = m_j + r_j$ with $m_j = \lfloor T/k_j \rfloor$; then $r_j k_j \to 0$, $\|S_{k_j}^{r_j}\| \le C$, and the same estimate with $r_j$ steps shows $S_{k_j}^{r_j} v \to v$ for every $v$. For the converse, suppose the scheme is convergent but not stable. Then for every $\tau$ the norms are unbounded, so there are $k_j \to 0$ and $n_j$ with $n_j k_j \le T$ and $\|S_{k_j}^{n_j}\| \to \infty$; after passing to a subsequence, $n_j k_j \to t \in [0, T]$. Convergence makes $(S_{k_j}^{n_j} u_0)_j$ convergent, hence bounded, for every $u_0 \in \mathcal B$, and the uniform boundedness principle bounds $\|S_{k_j}^{n_j}\|$, a contradiction.

## Depends on

- [Consistency, stability and convergence of a linear scheme](lax-richtmyer-consistency-stability-and-convergence.md)

## Proof depends on

- [Uniform boundedness principle](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/uniform-boundedness-principle.md)

## Related topics

- [Consistency and stability imply convergence](../../numerical-boundary-value-problems/consistency-and-stability-imply-convergence.md): the stationary counterpart.
- [Dahlquist equivalence theorem](../../linear-multistep-methods/dahlquist-equivalence-theorem.md): the counterpart for linear multistep methods, valid for nonlinear equations as well.
- [Nonconvergence of schemes violating the CFL condition](../nonconvergence-of-schemes-violating-the-cfl-condition.md)

## Sources

- L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential Equations*, unpublished text, 1996, available from the author's web page, Section 4.2, Theorem 4.1 (Lax equivalence theorem) and Theorem 4.2 (global accuracy: a convergent method of order of accuracy $p$ has error $O(k^p)$ uniformly for $t \in [0, T]$, under additional smoothness assumptions the source does not spell out, here the order-$p$ consistency on $\mathcal D$). The source leaves both proofs unwritten and refers to Richtmyer and Morton; the outline above is the classical argument. <https://people.maths.ox.ac.uk/trefethen/pdetext.html>
- B. Seibold, *18.336 Numerical Methods for Partial Differential Equations*, MIT OpenCourseWare, spring 2009, lecture 6, "Lax Equivalence Theorem: consistency + stability ⟺ convergence" and the global error statement. <https://ocw.mit.edu/courses/18-336-numerical-methods-for-partial-differential-equations-spring-2009/resources/mit18_336s09_lec6/>
