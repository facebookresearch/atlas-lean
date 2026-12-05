# Tempered distributions with the pointwise topology

Let $E$ be a real normed vector space and $F$ a complex module with an additive group and a topology. The space of $F$-valued tempered distributions on $E$ is the space of continuous complex-linear maps from $\mathcal S(E,\mathbb C)$ to $F$, with the topology of pointwise convergence on Schwartz test functions. In this topology a net $u_i$ converges to $u$ exactly when $u_i(\phi)\to u(\phi)$ in $F$ for each $\phi\in\mathcal S(E,\mathbb C)$.

For $E=\mathbb R^n$ and $F=\mathbb C$ this specifies the weak dual topology. The strong dual topology is instead defined using uniform convergence on bounded sets.

## Sources

- The mathlib Community, [TemperedDistribution.lean at `fc4f59e5`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/TemperedDistribution.lean#L45-L61), `TemperedDistribution` and the accompanying comparison of pointwise and strong dual topologies.
