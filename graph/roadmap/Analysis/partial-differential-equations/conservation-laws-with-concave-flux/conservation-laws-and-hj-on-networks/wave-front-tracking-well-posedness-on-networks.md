# Wave-front tracking existence on road networks with two-in, two-out junctions

On a road network whose junctions each have two incoming and two outgoing roads, wave-front tracking with the flux-maximizing Riemann solver gives an admissible solution on every time interval $[0, T]$ for initial data of bounded total variation.

Let $(\mathcal{I}, \mathcal{J})$ be a road network carrying one flux $f$ that is smooth and strictly concave on $[0, 1]$ with $f'' \le -c < 0$ and $f(0) = f(1) = 0$. Assume that every junction has exactly two incoming and two outgoing roads, with traffic distribution matrix

$$
A = \begin{pmatrix} \alpha & \beta \\ 1 - \alpha & 1 - \beta \end{pmatrix}, \qquad \alpha, \beta \in (0, 1),\ \alpha \ne \beta,
$$

so that condition (C) holds. An **admissible solution** for $L^\infty$ initial data $\bar{\rho}_i$ is a family $\rho = (\rho_1, \dots, \rho_N)$, continuous from $[0, \infty)$ into $L^1_{\mathrm{loc}}$, such that each $\rho_i$ is a weak entropic solution on $I_i$ with $\rho_i(0, x) = \bar{\rho}_i(x)$ for a.e. $x$, and $\rho$ is a weak solution at each junction and, when of bounded variation, an admissible weak solution there.

**Theorem.** For every $C > 0$ and every $T > 0$, an admissible solution defined on $[0, T]$ exists for every initial datum in the closure, in $L^1_{\mathrm{loc}}$, of $\{\bar{\rho} : \mathrm{TV}(\bar{\rho}) \le C\}$.

## Remarks

The source's claims beyond the statement above. Coclite–Garavello–Piccoli, Section 5: "The case where junctions have at most two incoming roads and at most two outgoing roads can be treated in the same way." Section 1: "We can also deal with roads with different fluxes: this can be treated in the same way with the necessary notational modifications." The source gives no separate proof of either case.

## Depends on

- [Coclite–Garavello–Piccoli flux-maximizing Riemann solver at a junction](garavello-piccoli-flux-maximization-solver.md)
- [Road network and weak solution at a junction](road-network-and-weak-entropy-solution-at-junction.md)

## Proof depends on

- [Coclite–Garavello–Piccoli flux-maximizing Riemann solver at a junction](garavello-piccoli-flux-maximization-solver.md)
- [Road network and weak solution at a junction](road-network-and-weak-entropy-solution-at-junction.md)
- [Riemann solution for the concave LWR conservation law](../macroscopic-traffic-flow-pdes/lwr-riemann-problem-shocks-and-rarefactions.md)

## Expansion

A full expansion splits this node into: (1) the wave-front tracking construction, with rarefactions split into fans of rarefaction shocks (Coclite–Garavello–Piccoli, Section 4); (2) the estimates on the total variation of the flux at interactions of waves with a junction (Lemmas 5.1–5.5); (3) the bound on big waves near a junction (Lemma 5.6) and the compactness argument in the proof of Theorem 5.1, needed because the total variation of the flux does not control that of the density near $\sigma$.

## Sources

- [G. M. Coclite, M. Garavello, and B. Piccoli, Traffic flow on a road network, *SIAM J. Math. Anal.* 36 (2005), 1862–1886](https://doi.org/10.1137/S0036141004402683), Definition 2.2, Sections 4–5, eq. (5.16) and Theorem 5.1 (numbering of the authors' copy).
