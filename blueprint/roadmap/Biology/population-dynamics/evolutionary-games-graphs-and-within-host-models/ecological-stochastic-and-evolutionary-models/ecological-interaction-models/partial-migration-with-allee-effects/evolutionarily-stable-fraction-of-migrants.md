# Evolutionarily stable fraction of migrants

This page concerns the evolution of the fraction of eggs that become migrants in a partially migrating population whose migrants have an Allee effect. It asks whether the coupled ecological and evolutionary dynamics have a stable equilibrium strategy, and what that strategy is.

**Model.** Eggs $x_1$, migrant adults $x_M$ and resident (non-migrant) adults $x_N$ evolve by the stage-structured map

$$x_1(t+1) = f_M(z_M)x_M + f_N(z_N)x_N, \qquad x_M(t+1) = \phi s_M x_1, \qquad x_N(t+1) = (1 - \phi)s_N x_1,$$

where a fraction $\phi \in [0, 1]$ of surviving eggs become migrants, $s_M, s_N \in (0, 1]$ are survival probabilities, $f_M$ and $f_N$ are the per-capita fertilities of migrants and residents, and competition is felt through $z_M = x_M + p x_N$ and $z_N = x_N + q x_M$ with $0 < p, q < 1$. Here $p$ is the fraction of the resident population that competes with each migrant adult, and $q$ is the fraction of the migrant population that competes with each resident adult. Let $\tilde x_N$ solve $s_N f_N(z) = 1$ (resident carrying capacity) and $\hat x_M$ be the larger solution of $s_M f_M(z) = 1$ (migrant carrying capacity).

**Hypotheses.** (H1) $f_M$ is smooth and unimodal (an Allee effect: increasing at low density, with a unique critical point $C_0$ where it is maximal), there is a threshold density $A > 0$ with $f_M < 1$ on $(0, A)$ and $f_M > 1$ somewhere beyond $A$, $s_M f_M(C_0) > 1$, and $z \mapsto z f_M(z)$ is increasing; (H2) $f_N$ is smooth and decreasing, $z \mapsto z f_N(z)$ is increasing, and $s_N f_N(0) > 1$; (H3) with $d_1(\phi) = \phi s_M + p(1-\phi)s_N$, $d_2(\phi) = q\phi s_M + (1-\phi)s_N$ and $Q_\phi(x) = \phi s_M f_M(d_1x) + (1-\phi)s_N f_N(d_2x)$, for each $\phi \in (0,1)$ the equation $Q_\phi(x) = 1$ has at most one root in $(0, C_0/d_1(\phi))$; moreover $C_0 < p\tilde x_N$, $qs_M < s_N$ and $ps_N < s_M$.

**Evolution of the strategy.** An individual's allocation strategy is $v$, and the mean strategy $\phi(t)$ of the population evolves by the Lande-type equation $\phi(t+1) = \phi(t) + \frac{\sigma^2}{2R_0}\,\partial_v R_0(x(t), v)|_{v = \phi(t)}$. This equation is coupled with the map above, in which $\phi$ is replaced by $\phi(t)$, and together they form the eco-evolutionary system. Here $x(t) = (x_1(t), x_M(t), x_N(t))$, and $\sigma^2 \ge 0$ is the variance of the individual strategies about the mean strategy (it sets the speed of evolution). $R_0(x, v) = v s_M f_M(z_M) + (1 - v) s_N f_N(z_N)$ is the inherent net reproductive number of an individual with strategy $v$ in the population state $x$. A strategy $\phi^*$ is an evolutionarily stable strategy (ESS) if $(x^*(\phi^*), \phi^*)$, a stable fixed point of the eco-evolutionary system for $\sigma^2 = 0$, is a locally asymptotically stable fixed point of that system for small $\sigma^2 > 0$.

**Theorem.** Under (H1)–(H3), if $\sigma^2 > 0$, $q\hat x_M < \tilde x_N$ and $p\tilde x_N < \hat x_M$, the eco-evolutionary system has an equilibrium $(x^*(\phi^*), \phi^*)$ with
$$\phi^* = \frac{\rho}{\rho + s_M/s_N}, \qquad \rho = \frac{\hat x_M - p\tilde x_N}{\tilde x_N - q\hat x_M},$$
where $x^*(\phi^*)$ is the unique stable positive fixed point of the ecological map at $\phi = \phi^*$. For small $\sigma^2 > 0$ it is locally asymptotically stable, so $\phi^*$ is the unique evolutionarily stable strategy.

## Expansion

At an evolutionary equilibrium the per-capita fitness of migrants and residents must be equal, $s_M f_M(z_M) = s_N f_N(z_N) = 1$, which pins $z_M = \hat x_M$ and $z_N = \tilde x_N$. Solving the linear competition relations for the adult densities gives $x_M/x_N = \rho$, and since $x_M/x_N = \phi s_M/((1 - \phi)s_N)$ this yields the formula for $\phi^*$; the two carrying-capacity inequalities make both densities positive. Partial migration, the coexistence of both morphs, is therefore stable despite the Allee effect, provided migrants start above the Allee threshold.

## Sources

- Yogesh Trivedi, Ram Singh and Anushaya Mohapatra, "The evolutionary stability of partial migration with Allee effects", Journal of Difference Equations and Applications 30 (2024), 1172–1193, <https://doi.org/10.1080/10236198.2024.2339334>; numbering as in arXiv:2203.00321: Theorem 3.3.
