# Uniqueness from an interior time on a closed interval

Let $E$ be a real normed space, $a<t_0<b$, and $V:\mathbb R\times E\to E$. Let $S_t\subseteq E$ be given for each real $t$. Assume there is a constant $K\ge 0$ such that for every $t\in(a,b)$ the map $V(t,\cdot)$ is $K$-Lipschitz on $S_t$.

Suppose $f,g:\mathbb R\to E$ are continuous on $[a,b]$ and that for every $t\in(a,b)$ both $f(t)$ and $g(t)$ belong to $S_t$, with

$$f'(t)=V(t,f(t)),\qquad g'(t)=V(t,g(t)).$$

If $f(t_0)=g(t_0)$, then $f(t)=g(t)$ for all $t\in[a,b]$.

## Sources

- Mathlib, [`ODE_solution_unique_of_mem_Icc`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/ExistUnique.lean#L252).
