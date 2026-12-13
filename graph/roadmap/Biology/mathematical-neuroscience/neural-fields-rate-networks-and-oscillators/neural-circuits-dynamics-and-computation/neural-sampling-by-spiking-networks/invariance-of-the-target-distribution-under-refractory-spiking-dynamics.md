# Invariance of the target distribution under absolutely refractory spiking dynamics

Let $\tau > 0$ and $p$ satisfy the neural computability condition with membrane potentials $u_k$, and give each neuron an internal state $\zeta_k \in \{0, 1, \dots, \tau\}$ with $z_k = 1$ iff $\zeta_k \ge 1$ (i.e. $\zeta_k \ne 0$; the neuron spiked within the last $\tau$ steps). The single-neuron transition operator $T^k$ changes only $\zeta_k$:

- if $\zeta_k \in \{0, 1\}$, the neuron spikes, $\zeta_k \to \tau$, with probability $\sigma(u_k - \log \tau)$, and otherwise $\zeta_k \to 0$;
- if $\zeta_k \ge 2$, then $\zeta_k \to \zeta_k - 1$ with probability one (absolute refractoriness),

where $\sigma(x) = 1/(1 + e^{-x})$. The joint distribution is $p(\zeta) = p(z(\zeta))/\tau^{\#\{k : \zeta_k \ne 0\}}$. If $p(z) > 0$ for all $z$ and $\sum_z p(z) = 1$, each $T^k$ leaves invariant the joint distribution $p(\zeta)$ of the internal states, the composition $T = T^K \circ \cdots \circ T^1$ is irreducible and aperiodic (all $n$-step transition probabilities positive for large $n$), and $p(\zeta)$ is its unique invariant distribution, with marginal $p(z)$ on the spike variables. Hence, from any initial state, the $n$-step distribution converges to $p(\zeta)$ and its spike marginal converges to $p$ (the spiking network produces samples from $p$ after burn-in).

## Sources

- Buesing L, Bill J, Nessler B, Maass W. Neural dynamics as sampling: a model for stochastic computation in recurrent networks of spiking neurons. *PLoS Computational Biology* 7:e1002211 (2011), Results, "Neural sampling" and "Neural sampling in discrete time", Theorem 1, equations (4)–(10). DOI <https://doi.org/10.1371/journal.pcbi.1002211>. PMCID PMC3207943.
