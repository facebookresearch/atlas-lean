# Mean-field MTBDP empirical measure convergence

This page concerns a system of $N$ lineages. Each lineage is a multitype birth–death process (MTBDP) whose rates depend on its own state and, weakly, on the empirical distribution of all lineage states. The question is how this empirical distribution evolves as the number $N$ of lineages grows to infinity.

**Model.** Consider $N$ lineages (e.g. B-cell families in a germinal centre, or clades), lineage $j$ having state $\mathbf z_j\in\mathbb N_0^D$, the numbers of particles of each of $D$ types. Here $\mathbb N_0$ is the set of non-negative integers, and $z_{j,i}$ is the number of type-$i$ particles in lineage $j$. Let $\pi_{\mathbf z}=\frac1N\sum_j\delta_{\mathbf z_j}$ be the empirical distribution of lineage states, where $\delta_{\mathbf y}$ is the unit point mass at $\mathbf y$. For a probability measure $\nu$ on $\mathbb N_0^D$, write $\nu_{\{\mathbf y\}}=\nu(\{\mathbf y\})$. The total variation distance is $\|\nu-\nu'\|_{TV}=\frac12\sum_{\mathbf y\in\mathbb N_0^D}|\nu_{\{\mathbf y\}}-\nu'_{\{\mathbf y\}}|$, and $\|\mathbf y\|_1=\sum_i y_i$. Within lineage $j$, a type-$i$ particle is born at rate $b^i(\mathbf z_j,\pi_{\mathbf z})$, dies at rate $d^i(\mathbf z_j,\pi_{\mathbf z})$ and mutates to type $k$ at rate $m^{i,k}(\mathbf z_j,\pi_{\mathbf z})$ (all zero if $z_{j,i}=0$). So interactions are strong within a lineage (e.g. carrying capacity) and weak, through $\pi$, between lineages (e.g. competition for a shared resource or frequency-dependent selection). Assume linear growth, $b^i,d^i,m^{i,k}\le L(\|\mathbf y\|_1+1)$ for a constant $L$, and Lipschitz continuity $|b^i(\mathbf y,\nu)-b^i(\mathbf y',\nu')|\le L(\|\mathbf y-\mathbf y'\|_1+\|\nu-\nu'\|_{TV})$, and likewise for $d^i,m^{i,k}$.

Let $\mathbf Z^N(t)=(\mathbf Z^N_1(t),\dots,\mathbf Z^N_N(t))$ be the state of the system at time $t\ge0$. The initial lineages are exchangeable with empirical law $\nu^N$ when $\mathbf Z^N(0)$ is uniformly distributed over the system states whose empirical distribution is $\nu^N$. Let $e_i$ be the $i$th unit vector in $\mathbb N_0^D$. In the forward system below, $v_{\{\mathbf y\}}$ and all rates at $\mathbf y$ are taken to be zero when $\mathbf y\notin\mathbb N_0^D$.

**Theorem.** If the initial lineages are exchangeable with empirical law $\nu^N\to\nu$, then the empirical measure process $\Pi^N(t)=\pi_{\mathbf Z^N(t)}$ converges in distribution to the deterministic path $v(t)$, the unique solution of the nonlinear Kolmogorov forward system

$$v'_{\{\mathbf y\}}=-v_{\{\mathbf y\}}\sum_i\Big(b^i(\mathbf y,v)+d^i(\mathbf y,v)+\sum_{k\ne i}m^{i,k}(\mathbf y,v)\Big)+\sum_i\Big(v_{\{\mathbf y-e_i\}}b^i(\mathbf y-e_i,v)+v_{\{\mathbf y+e_i\}}d^i(\mathbf y+e_i,v)+\sum_{k\ne i}v_{\{\mathbf y-e_k+e_i\}}m^{i,k}(\mathbf y-e_k+e_i,v)\Big),$$

$v(0)=\nu$.

## Expansion

Each lineage interacts with the others only through the empirical measure, so as $N\to\infty$ the law of large numbers replaces $\pi$ by the deterministic flow $v$. Because rates are unbounded in lineage size, the proof first freezes lineages above a size $\kappa$, proves convergence for the truncated system, and shows the truncation error is small uniformly in $N$.

## Sources

- William S. DeWitt, Steven N. Evans, Ella Hiesmayr and Sebastian Hummel, "Mean-field interacting multi-type birth–death processes with a view to applications in phylodynamics", Theoretical Population Biology 159 (2024), 1–12, <https://doi.org/10.1016/j.tpb.2024.07.002>; numbering as in arXiv:2307.06010: Theorem 2.5 (Section 2).
