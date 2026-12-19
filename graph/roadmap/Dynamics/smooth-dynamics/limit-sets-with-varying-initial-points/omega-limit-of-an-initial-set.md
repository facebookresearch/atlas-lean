# Omega-limit of an initial set

Let $F$ be a filter on an index set $T$, let $X$ be a subset of a set $A$, and let $\Phi:T\times A\to B$ be any map into a topological space. The omega-limit of $X$ along $F$ is

$$
\omega_F(\Phi,X)=\bigcap_{U\in F}\overline{\{\Phi(t,x):t\in U,\ x\in X\}}.
$$

The closure is taken in $B$. In forward time, $\omega_+(X)$ denotes this construction with the filter $t\to+\infty$.

## Sources

- Mathlib, [`omegaLimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/OmegaLimit.lean#L50 "omegaLimit"), the general filter definition.
- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=240), AMS Graduate Studies in Mathematics 140 (2012), author’s preliminary version, §8.1, pp. 229–230, the Euclidean flow definition before (8.2) and the intersection of closed tails in (8.6); these are the forward-time specialization, not the arbitrary-filter definition.
