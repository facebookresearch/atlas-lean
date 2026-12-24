# Positivity in an orthonormal basis

Let $E$ be a real or complex inner product space with an orthonormal basis $b=(b_i)_{i\in I}$ indexed by a finite set $I$, possibly empty. For a linear operator $T:E\to E$, the matrix of $T$ in $b$ is positive semidefinite if and only if $T$ is [positive](../positive-operator-hilbert.md), that is,

$$
\langle Tx,y\rangle=\langle x,Ty\rangle
\quad\text{and}\quad
\operatorname{Re}\langle Tx,x\rangle\ge 0
\qquad (x,y\in E).
$$

## Sources

- Mathlib, [`LinearMap.posSemidef_toMatrix_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Positive.lean#L221-L228) and [`LinearMap.IsPositive`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Positive.lean#L59-L62).
