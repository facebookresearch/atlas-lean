# Stability from unique positive invariant density

This page asks when a stochastic semigroup on an $L^1$ space converges to one density from every initial density. It concerns partially integral semigroups, whose operators dominate a nontrivial integral operator, and which have exactly one invariant density.

**Stochastic semigroups.** Let $(E,\Sigma,m)$ be a $\sigma$-finite measure space and $D$ the set of densities ($f \ge 0$, $\|f\|_{L^1} = 1$). A stochastic semigroup $\{P(t)\}_{t\ge0}$ on $L^1(E,\Sigma,m)$ is a $C_0$-semigroup of linear operators on $L^1(E,\Sigma,m)$ that maps $D$ to $D$. Here $\|\cdot\|$ is the norm of $L^1(E,\Sigma,m)$, and "a.e." means $m$-almost everywhere. A density $f_*$ is **invariant** if $P(t)f_* = f_*$ for each $t > 0$. The semigroup is

- **asymptotically stable** if there is a density $f_*$ with $\lim_{t\to\infty}\|P(t)f - f_*\| = 0$ for all $f \in D$ (then $f_*$ is invariant);
- **partially integral** if there is a measurable kernel $k(t,x,y) \ge 0$ with $P(t)f(x) \ge \int_E k(t,x,y)f(y)\,m(dy)$ for all densities and $\iint k(t,x,y)\,m(dy)\,m(dx) > 0$ for some $t > 0$.

**Theorem.** A partially integral stochastic semigroup with a unique invariant density $f_* > 0$ a.e. is asymptotically stable.

## Expansion

Partial integrality supplies a nontrivial absolutely continuous lower part of the transition kernel.

## Sources

- Ryszard Rudnicki, Marta Tyran-Kamińska, "Piecewise Deterministic Markov Processes in Biological Models", in Springer Proceedings in Mathematics & Statistics (2015), 235–255, <https://doi.org/10.1007/978-3-319-12145-1_15>. Published version of arXiv:1512.02093, cited next; locators there refer to the arXiv version.
- Ryszard Rudnicki, Marta Tyran-Kamińska, "Piecewise deterministic Markov processes in biological models", arXiv (2015). Section 4 "Long time behavior", Theorem 1. <https://doi.org/10.48550/arXiv.1512.02093>
