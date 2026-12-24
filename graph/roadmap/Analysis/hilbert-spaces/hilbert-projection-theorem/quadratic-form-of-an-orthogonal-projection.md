# The quadratic form of an orthogonal projection

Let $E$ be a real or complex inner product space, with the inner product linear in the second argument. Let $U$ be a linear subspace that admits an orthogonal projection: for every $x\in E$ there is a vector $P_U x\in U$ such that $x-P_U x$ is orthogonal to $U$. Then for all $x\in E$,

$$
\operatorname{Re}\langle P_U x,x\rangle=\|P_U x\|^2.
$$

Here the inner product uses $P_U x$ as a vector in $E$, and the norm is the induced norm on $U$. Over the reals, $\operatorname{Re}$ is the identity.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`Submodule.re_inner_starProjection_eq_normSq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean#L704 "Submodule.re_inner_starProjection_eq_normSq").
