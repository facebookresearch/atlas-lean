# Parallelogram law for a seminorm induced by a Hermitian form

Let $E$ be a seminormed vector space over $\mathbb R$ or $\mathbb C$. Suppose $B$ is a Hermitian form on $E$, conjugate-linear in its first argument, with $\|v\|^2=\operatorname{Re} B(v,v)$ for every $v\in E$. The seminorm may vanish on nonzero vectors. For all $x,y\in E$,

$$
\|x+y\|^2+\|x-y\|^2=2\bigl(\|x\|^2+\|y\|^2\bigr).
$$

## Sources

- The mathlib Community, *mathlib4*, [`parallelogram_law_with_norm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Basic.lean#L498-L501) and the [compatibility conditions on the form](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Defs.lean#L110-L119).
