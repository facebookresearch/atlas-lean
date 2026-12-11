# Omega-limit of an initial set

Let $F$ be a filter on an index set $T$, let $X$ be a subset of a set $A$, and let $\Phi:T\times A\to B$ be any map into a topological space. The omega-limit of $X$ along $F$ is

$$
\omega_F(\Phi,X)=\bigcap_{U\in F}\overline{\{\Phi(t,x):t\in U,\ x\in X\}}.
$$

The closure is in $B$. For a forward-complete Euclidean flow and the filter $t\to+\infty$, this is the forward limit set $\omega_+(X)$: a point belongs to it when $\Phi(t_j,x_j)$ tends to that point for some $t_j\to+\infty$ and $x_j\in X$. The initial point can change with $j$.

## Sources

- Mathlib, [`omegaLimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/OmegaLimit.lean#L50 "omegaLimit"), the general filter definition.
- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=240), AMS Graduate Studies in Mathematics 140, §8.1, pp. 229–230, the Euclidean flow definition before (8.2) and the intersection of closed tails in (8.6); these are the forward-time specialization, not the arbitrary-filter definition.
