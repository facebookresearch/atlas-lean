# Bistability under a strong migrant Allee effect

This page concerns a stage-structured model of a partially migrating population in which only the migrants have an Allee effect. It asks whether, when many eggs become migrants, the population can settle either at extinction or at a nonzero equilibrium, depending on where it starts.

**Model.** Eggs $x_1$, migrant adults $x_M$ and resident (non-migrant) adults $x_N$ evolve by the stage-structured map

$$x_1(t+1) = f_M(z_M)x_M + f_N(z_N)x_N, \qquad x_M(t+1) = \phi s_M x_1, \qquad x_N(t+1) = (1 - \phi)s_N x_1,$$

where a fraction $\phi \in [0, 1]$ of surviving eggs become migrants, $s_M, s_N \in (0, 1]$ are survival probabilities, $f_M$ and $f_N$ are the per-capita fertilities of migrants and residents, and competition is felt through $z_M = x_M + p x_N$ and $z_N = x_N + q x_M$ with $0 < p, q < 1$. Here $p$ is the fraction of the resident population that competes with each migrant adult, and $q$ is the fraction of the migrant population that competes with each resident adult. Let $\tilde x_N$ solve $s_N f_N(z) = 1$ (resident carrying capacity). The extinction state is the zero fixed point $x_1 = x_M = x_N = 0$ of the map. The map is bistable at a given $\phi$ when it has two distinct locally stable fixed points: the extinction state and a nonzero fixed point.

**Hypotheses.** (H1) $f_M$ is smooth and unimodal (an Allee effect: increasing at low density, with a unique critical point $C_0$ where it is maximal), there is a threshold density $A > 0$ with $f_M < 1$ on $(0, A)$ and $f_M > 1$ somewhere beyond $A$, $s_M f_M(C_0) > 1$, and $z \mapsto z f_M(z)$ is increasing; (H2) $f_N$ is smooth and decreasing, $z \mapsto z f_N(z)$ is increasing, and $s_N f_N(0) > 1$; (H3) with $d_1(\phi) = \phi s_M + p(1-\phi)s_N$, $d_2(\phi) = q\phi s_M + (1-\phi)s_N$ and $Q_\phi(x) = \phi s_M f_M(d_1x) + (1-\phi)s_N f_N(d_2x)$, for each $\phi \in (0,1)$ the equation $Q_\phi(x) = 1$ has at most one root in $(0, C_0/d_1(\phi))$; moreover $C_0 < p\tilde x_N$, $qs_M < s_N$ and $ps_N < s_M$.

**Theorem.** Under (H1)–(H3), with $\phi_1 = \dfrac{1 - s_N f_N(0)}{s_M f_M(0) - s_N f_N(0)}$, for every $\phi \in (\phi_1, 1]$ the extinction state and a nonzero fixed point of the map are both locally stable: a strong migrant Allee effect thus creates bistability when migration is common.

## Sources

- Yogesh Trivedi, Ram Singh and Anushaya Mohapatra, "The evolutionary stability of partial migration with Allee effects", Journal of Difference Equations and Applications 30 (2024), 1172–1193, <https://doi.org/10.1080/10236198.2024.2339334>; numbering as in arXiv:2203.00321: Theorem 2.10, parts 1–3.
