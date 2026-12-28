# Fixed vectors of an orthogonal reflection

Let $V$ be a real or complex inner product space and $U$ a linear subspace. Assume that every $v\in V$ admits an orthogonal decomposition $v=u+w$ with $u\in U$ and $w\in U^\perp$. Write $r_U$ for the reflection $u+w\mapsto u-w$.

For every $v\in V$,

$$
r_U(v)=v\quad\Longleftrightarrow\quad v\in U.
$$

## Sources

- Mathlib, [`Submodule.reflection_eq_self_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Projection/Reflection.lean#L114 "Submodule.reflection_eq_self_iff").
