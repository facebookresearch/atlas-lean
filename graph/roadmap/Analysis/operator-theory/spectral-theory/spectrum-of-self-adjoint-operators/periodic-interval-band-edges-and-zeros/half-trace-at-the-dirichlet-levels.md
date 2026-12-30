# Alternating signs of the half-trace at Dirichlet levels

Let $\ell>0$ and let $p\in C^1(\mathbb R)$ and $q,r\in C(\mathbb R)$ be real and
$\ell$-periodic, with $p,r>0$. For $-(pu')'+qu=Eru$ at real energy $E$, let $M(E)$
carry the state $(u,pu')$ from $0$ to $\ell$. Write $\Delta(E)=\operatorname{tr}M(E)/2$.

List the Dirichlet eigenvalues for $u(0)=u(\ell)=0$ increasingly as
$\lambda_1<\lambda_2<\cdots$, starting at index one. Let $s(E,x)$ be the solution
with initial state $(0,1)$. Put $v_j=p(\ell)s'(\lambda_j,\ell)$, where the prime
denotes the spatial derivative. Then $\lambda_j\to+\infty$ and for every $j\ge1$,

$$
(-1)^j v_j>0,\qquad
\Delta(\lambda_j)=\tfrac12(v_j+v_j^{-1}),\qquad
(-1)^j\Delta(\lambda_j)\ge1.
$$

Equality in the last inequality holds exactly when $v_j=(-1)^j$.

## Depends on

- [Half-trace for a weighted periodic equation](../../../../ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/stationary-floquet-band-edges/half-trace-for-a-weighted-periodic-equation.md)
- [Coupled and equal-angle separated conditions over one period](endpoint-conditions-over-one-coefficient-period.md)

## Proof depends on

- [Terminal phase at the ordered shooting eigenvalues](../../../../numerical-analysis/discretization-of-differential-equations/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/terminal-phase-at-ordered-eigenvalues.md), with left angle zero and right angle $\pi$.
- [Prüfer coordinates of a nonzero solution](../../../../numerical-analysis/discretization-of-differential-equations/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/prufer-radius-and-continuous-phase.md)
- [Spectral theorem for regular Sturm–Liouville problems](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/eigenfunction-basis.md), for discreteness.
- [Liouville's formula for the principal matrix solution](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-liouville-det.md)

## Expansion

Check the change from zero-based shooting indices to one-based Dirichlet indices and
allow equality in the half-trace bound without assuming a scalar period matrix.

## Sources

Derived here from the linked shooting and determinant formulas. For the band ordering see
Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, preliminary version,
§5.6, Theorem 5.33, pp. 179–180.
