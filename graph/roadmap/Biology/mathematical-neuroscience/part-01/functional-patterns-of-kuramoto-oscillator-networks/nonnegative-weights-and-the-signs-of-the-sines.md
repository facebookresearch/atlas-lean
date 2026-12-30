# Feasibility with nonnegative weights depends only on the signs of the sines

Let $V$ be a set, $E$ a finite set, and $B$ a real matrix with rows indexed by $V$ and columns indexed by $E$. Let $w \in \mathbb R^V$, and let $x, x' \in \mathbb R^E$ satisfy

$$\mathrm{sign}(\sin x'_e) = \mathrm{sign}(\sin x_e) \qquad \text{for every } e \in E,$$

where the sign of $0$ is $0$. For $y \in \mathbb R^E$, let $D(y) = \mathrm{diag}(\sin y_e)$ be the [sine matrix](../../coupled-oscillators/phase-sine-matrix.md) of $y$. There are weights $\delta \in \mathbb R^E$ with $\delta_e \ge 0$ for every $e \in E$ and $B\,D(x)\,\delta = w$ if and only if there are weights $\delta' \in \mathbb R^E$ with $\delta'_e \ge 0$ for every $e \in E$ and $B\,D(x')\,\delta' = w$.

For a phase-locked state of a Kuramoto network, $B$ is the incidence matrix of the network, $x$ the phase differences on its edges and $w$ the centered natural frequencies, as in [Phase-locked trajectories of a Kuramoto network](phase-locked-trajectories-of-a-kuramoto-network.md).

## Sources

- T. Menara, G. Baggio, D. S. Bassett and F. Pasqualetti, "Functional control of oscillator networks", Nature Communications 13 (2022), 4721, Results, "Feasible functional patterns in positive networks", <https://doi.org/10.1038/s41467-022-31733-2>, PMCID PMC9372149, for Problem (5), with $B$ the oriented incidence matrix of an undirected graph and $w$ the centered natural frequencies.
