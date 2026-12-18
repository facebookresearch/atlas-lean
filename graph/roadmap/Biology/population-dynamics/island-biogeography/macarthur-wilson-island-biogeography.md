# MacArthur–Wilson equilibrium theory of island biogeography

This node covers the mathematical theory of island biogeography of R. H. MacArthur and E. O. Wilson (1963, 1967). Let a mainland species pool contain $P$ species, and let $S(t) \in \{0, 1, \dots, P\}$ be the number of species present on an island of area $A$ and distance $D$ from the mainland. Model $S(t)$ as a finite-state birth–death continuous-time Markov chain with state-dependent immigration rate $I(S) = \lambda(D)(P - S)$ (strictly decreasing in $S$, vanishing at $S = P$) and extinction rate $E(S) = \mu(A)\, S$ (strictly increasing in $S$, vanishing at $S = 0$; or general monotone $I(S), E(S)$). MacArthur and Wilson proved:

1. In the deterministic mean-field equation $\dot{S} = I(S) - E(S)$, there exists a unique globally attracting equilibrium richness $S^* \in (0, P)$ satisfying $I(S^*) = E(S^*)$ with positive equilibrium species turnover rate $T^* = I(S^*) = E(S^*)$.
2. In the stochastic linear birth–death chain, the unique stationary distribution of $S(t)$ is exact $\mathrm{Binomial}\!\left(P,\; \frac{\lambda}{\lambda + \mu}\right)$, with mean $\mathbb{E}[S] = P\,\lambda / (\lambda + \mu)$ and explicit relaxation timescale $(\lambda + \mu)^{-1}$, and power-law dependence of $\mu(A)$ yields the island species–area relation.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Deterministic monotone immigration–extinction ODE $\dot{S} = I(S) - E(S)$: existence, uniqueness, and global asymptotic stability of $S^*$ and turnover rate $T^* = I(S^*)$.
2. Stochastic finite-pool colonization–extinction Markov chain on $\{0, \dots, P\}$: detailed balance and exact binomial stationary distribution $\mathrm{Bin}(P, \lambda/(\lambda+\mu))$.
3. General nonlinear birth–death stationary distribution $\pi_k \propto \prod_{j=0}^{k-1} I(j)/E(j+1)$ and species–area / species–isolation comparative statics.

## Sources

- R. H. MacArthur and E. O. Wilson, *The Theory of Island Biogeography*, Monographs in Population Biology, Vol. 1, Princeton University Press, Princeton, 1967.
- R. H. MacArthur and E. O. Wilson, "An equilibrium theory of insular zoogeography", *Evolution* 17 (1963), 373–387.
