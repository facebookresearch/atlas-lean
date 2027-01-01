# The stable subspace of a linear differential equation

Let $E$ be a finite-dimensional complex normed space and let $A$ be a continuous linear operator on $E$. For a real number $t$, let $e^{tA}$ be the exponential of $tA$ in the algebra of continuous linear operators on $E$. The stable subspace of $A$ is the sum, over the complex numbers $\mu$ with $\operatorname{Re} \mu < 0$, of the maximal generalized eigenspaces $\bigcup_{k \ge 0} \ker (A - \mu I)^k$; only the eigenvalues of $A$ contribute nonzero terms.

For every $v \in E$ the following are equivalent:

1. $e^{tA} v \to 0$ as the real number $t$ tends to $+\infty$;
2. $v$ lies in the stable subspace of $A$;
3. there are constants $C \ge 0$ and $c > 0$ such that $\|e^{tA} v\| \le C e^{-c t}$ for all $t \ge 0$.

The convergence in 1 is along real times only, and the bound in 3 is required for $t \ge 0$ only; nothing is assumed about negative times.

## Background

- [Exponential stability of linear differential equations](asymptotic-stability-linear-differential-equations.md): for a real matrix, the case where the stable subspace is the whole space.

## Sources

- L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Springer, 2001 (not read; unverified).
