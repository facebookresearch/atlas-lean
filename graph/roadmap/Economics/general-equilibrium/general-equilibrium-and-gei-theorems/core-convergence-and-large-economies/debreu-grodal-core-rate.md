# Rate of convergence of the core

Debreu and Grodal showed that for smooth regular economies the core shrinks to the Walrasian allocations at rate one over the number of agents: core allocations of the r-fold replica lie within a constant times 1/r of equilibrium.

**Setting.** Let $\mathcal{E}$ be a base exchange economy with $m$ types. Type $t$ has endowment $\omega_t\in\mathbb{R}^{\ell}_{++}$ and a utility $u_t$ that is $C^2$ on $\mathbb{R}^{\ell}_{++}$ with strictly positive gradient, differentiably strictly convex (indifference surfaces have nonzero Gaussian curvature), and whose indifference surfaces through interior points are closed in $\mathbb{R}^{\ell}$. Assume $\mathcal{E}$ is regular: every Walrasian equilibrium is regular, so there are finitely many. Let $W\subseteq\mathbb{R}^{\ell m}$ be its set of Walrasian type allocations and $C_r\subseteq\mathbb{R}^{\ell m}$ the equal-treatment core of the replica $\mathcal{E}_r$.

**Theorem (Debreu 1975).** There is a constant $K$ such that for every $r\ge 1$

$$
\sup_{x\in C_r}\ \operatorname{dist}(x,W)\le\frac{K}{r}.
$$

**Theorem (Grodal 1975).** The same order $O(1/n)$ holds for purely competitive sequences of economies with $n$ agents whose characteristics lie in a compact set of smooth preferences and endowments and converge to a regular limit.

## Depends on

[Replica exchange economy](replica-exchange-economy.md)

## Proof depends on

None.

## Expansion

- By the Debreu-Scarf argument, core allocations of $\mathcal{E}_r$ cannot be blocked by coalitions with integer type compositions, which approximate every rational mix of types.
- A second-order expansion of utilities around a core allocation shows that a gap $\varepsilon$ from equilibrium admits a blocking coalition once $r$ exceeds a constant over $\varepsilon$.
- Regularity supplies a lower bound on the curvature terms and a uniform constant through the implicit function theorem near each of finitely many equilibria.

## Sources

- [Debreu (1975), The rate of convergence of the core of an economy, Journal of Mathematical Economics 2, 1-7](https://doi.org/10.1016/0304-4068(75)90008-7)
- [Grodal (1975), The rate of convergence of the core for a purely competitive sequence of economies, Journal of Mathematical Economics 2, 171-186](https://doi.org/10.1016/0304-4068(75)90022-1)
