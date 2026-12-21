# A hyperbolic Dirichlet inverse at distance one from the compact operators

On $Q=(0,\pi)^2$ let $A$ be the graph closure in $L^2(Q)$ of $\partial_x^2-5\partial_y^2$ acting on finite linear combinations of the Dirichlet modes $e_{mn}(x,y)=(2/\pi)\sin(mx)\sin(ny)$, $m,n\ge1$. Its inverse $B$ exists on all of $L^2(Q)$, with

$$
B e_{mn}=\frac{1}{5n^2-m^2}e_{mn},\qquad \|B\|=1.
$$

The distance from $B$ to the compact operators is exactly $1$. In particular no finite-rank approximation improves, in operator norm, on the zero operator. Thus uniqueness of the homogeneous Dirichlet problem here does not imply compactness of its solution operator.

## Depends on

- [Diagonal operator on ℓ²](../../integral-and-multiplication/diagonal-operators/diagonal-clm.md): in coefficient space the inverse acts diagonally by a bounded family of scalars. The graph-closure specification concerns $A$, not a requirement of two separate square-integrable second derivatives on every vector in its domain.
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): the distance to the compact operators means the infimum of $\|B-K\|$ over compact linear $K$ on $L^2(Q)$.

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): rescale the interval basis to $(0,\pi)$ and apply it successively in both variables (and to real and imaginary parts for complex scalars). This gives the orthonormal basis $e_{mn}$. Differentiation gives eigenvalues $d_{mn}=5n^2-m^2$. The closed domain in coordinates consists exactly of $u$ with $\sum_{m,n}|d_{mn}u_{mn}|^2<\infty$: convergence in graph norm implies convergence of both weighted and unweighted coordinates, and finite truncations approximate every such $u$ in both norms. For a classical $C^2(\overline Q)$ solution with zero boundary values, two integrations by parts in each variable give the same coefficient equation, since the sine and the solution both vanish at the endpoints. No positive integers satisfy $m^2=5n^2$, since $\sqrt 5$ is irrational. Thus the classical homogeneous solution vanishes, while on the closed domain division by the nonzero integers $d_{mn}$ gives an inverse on all of $L^2$ of norm at most one.
- [An orthonormal sequence tends weakly to $0$](../../../hilbert-spaces/weak-convergence-of-orthonormal-sequences/tendsto-apply-at-top-zero.md): start at $(m,n)=(2,1)$ and replace $(m,n)$ by $(9m+20n,4m+9n)$. Expanding squares shows this leaves $5n^2-m^2=1$ unchanged. Both indices increase strictly, so the associated modes form an orthonormal sequence $v_j$ tending weakly to zero. Since $Bv_j=v_j$ for all $j$, the operator norm is at least one.
- [Compact operators send weakly null sequences to norm null sequences](../complete-continuity-of-compact-operators/tendsto-apply-of-is-compact-operator-of-2.md): for compact $K$ one has $\|Kv_j\|\to0$. The lower bound $\|B-K\|\ge\|v_j-Kv_j\|\ge1-\|Kv_j\|$ gives distance at least one; $K=0$ attains the bound. Every bounded finite-rank operator is compact, so the same lower bound holds even if the allowed rank grows without bound.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=175), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Finding the homogeneous solutions on this Dirichlet square is posed as an exercise in the Problems to §§4.3–4.5, Problem 9, printed p. 165. The closed sine-series realization, its bounded inverse, the integer recurrence and the exact norm-approximation obstruction are deductions here.
