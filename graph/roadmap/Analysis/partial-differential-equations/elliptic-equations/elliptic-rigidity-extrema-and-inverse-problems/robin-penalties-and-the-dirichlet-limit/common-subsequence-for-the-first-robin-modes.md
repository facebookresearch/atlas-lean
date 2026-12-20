# A common subsequence for the first Robin modes

Fix a bounded smooth domain $\Omega\subset\mathbb R^d$, $d\ge1$, and a surface-measurable Dirichlet part $D\subseteq\partial\Omega$ whose relative boundary has surface measure zero. Write $R=\partial\Omega\setminus D$. Let the constant penalties $\alpha_n>0$ tend to $+\infty$ and fix an integer $k\ge1$.

For each $n$, take real eigenfunctions $u_{n,1},\ldots,u_{n,k}$ of the mixed form $Q_{\alpha_n,D}$, orthonormal in $L^2(\Omega)$, for its first $k$ eigenvalues in nondecreasing order with multiplicity. The compactness target is **one** strictly increasing sequence of indices $n_j$ and an $L^2(\Omega)$-orthonormal family $v_1,\ldots,v_k$ in $H^1_0(\Omega)$ such that, for every $1\le i\le k$,

$$
u_{n_j,i}\rightharpoonup v_i\quad\text{in }H^1(\Omega),\qquad
\|u_{n_j,i}-v_i\|_{L^2(\Omega)}\longrightarrow 0.
$$

Weak convergence here means convergence under every continuous linear functional. The choice of orthonormal modes within a repeated eigenvalue may vary with $n$.

## Depends on

- [Energy form for mixed Dirichlet and Robin data](energy-form-for-mixed-dirichlet-and-robin-data.md)
- [Mixed Laplacian eigenvalues by trial spaces](mixed-laplacian-eigenvalues-by-trial-spaces.md)
- [Sobolev space $H^1(U)$](../../weak-solutions-of-elliptic-equations/mem-h1-on.md)
- [Sobolev space $H^1_0(U)$](../../weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Eigenvalue comparison under a larger Dirichlet part](eigenvalue-comparison-under-a-larger-dirichlet-part.md): use the $k$-th full Dirichlet eigenvalue $\lambda_{D,k}(\Omega)$ as a bound independent of both $n$ and $i$.
- [Completeness of Sobolev spaces on open domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): weak subsequence extraction in $H^1$.
- [Rellich–Kondrachov compactness on bounded $C^1$ domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md): strong convergence in the volume norm.
- [Sobolev trace theorem](../../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md)
- [Bounded operators preserve weak convergence](../../../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/tendsto-apply-of-forall-tendsto.md): apply to the volume inclusion and the trace $T$.
- [Trace characterization of the zero-boundary Sobolev space](../../../../function-spaces/sobolev-spaces-and-variational-foundations/trace-characterization-of-zero-boundary-sobolev.md): use $p=2$ on the entire boundary.

## Expansion

Link the uniform $H^1$ bound for normalized modes and an $O(1/\alpha_n)$ upper bound for their squared trace norms on $R$. The finite-family step must cover preservation of all pairwise volume inner products and identification of the limiting traces on both boundary parts, without assuming that the eigenvalues are distinct.

## Sources

- Background for compactness and the single-mode trace estimate: [Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, 7 June 2021 snapshot (Theorem 13.1.3, p. 360, and §13.1.3, Theorem 13.1.6(iii), p. 362)][ivrii2021pde] (not read; unverified). The simultaneous extraction for $k$ modes is an expansion target, not attributed to this proof.

[ivrii2021pde]: https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=372
