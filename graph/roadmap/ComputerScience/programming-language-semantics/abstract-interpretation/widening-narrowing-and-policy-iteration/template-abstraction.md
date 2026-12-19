# Template abstraction by nonnegative multipliers

Let $m,n,r$ be nonnegative integers, $T\in\mathbb R^{m\times n}$ a template matrix and $P=\{x\in\mathbb R^n:Ax\le b\}$ an H-polyhedron with $A\in\mathbb R^{r\times n}$ and $b\in\mathbb R^r$. Vector inequalities are coordinatewise.

The *abstraction* $\alpha_T(P)$ in the template domain $\Sigma_T$ is $\bot_T$ if $P$ is empty. If $P$ is nonempty and $m=0$, it is $\top_T$.

For $P$ nonempty and $m>0$, form the multiplier set for each row $T_i$ of $T$:

$$
D_i=\{\lambda\in\mathbb R^r : \lambda\ge 0,\ A^\top\lambda=T_i^\top\}.
$$

The bound for this row is

$$
\alpha_T(P)_i=
\begin{cases}
+\infty & \text{if }D_i=\varnothing,\\
\min_{\lambda\in D_i} b^\top\lambda & \text{otherwise}.
\end{cases}
$$

For $a\in\Sigma_T$ with concretization $\gamma_T(a)$, define its *canonical representative* by $\operatorname{can}_T(a)=\alpha_T(\gamma_T(a))$. If some $a_j=-\infty$, or if $m=0$ and $a=\bot_T$, then $\gamma_T(a)=\varnothing$ and $\operatorname{can}_T(a)=\bot_T$. Otherwise, $\gamma_T(a)$ is described by the inequalities $T_jx\le a_j$ for the indices $j$ with $a_j\in\mathbb R$ (no constraints if there are no such indices).

## Depends on

- [Template polyhedra and their concretization](template-polyhedra.md)
- [H-polyhedron](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/h-polyhedron.md)

## Proof depends on

- [Strong LP duality in mixed form](../../../../Geometry/convex-geometry/linear-and-integer-optimization/mixed-form-duality/mixed-strong-duality.md): attainment of the minimum when both $P$ and $D_i$ are nonempty, with all primal variables free and all rows inequalities.

## Sources

- S. Sankaranarayanan, H. B. Sipma, and Z. Manna, [*Scalable Analysis of Linear Systems using Mathematical Programming*](https://theory.stanford.edu/~srirams/papers/vmcai05.pdf), VMCAI 2005, §3.1, the optimization problem preceding Definition 7 and Definitions 7 and 8 (authors' PDF, pp. 7–9).
