# Lipschitz dependence on initial data for LWR traffic on road networks

Solutions of the LWR model on road networks with the flux-maximizing Riemann solver need not depend Lipschitz continuously on the initial data in $L^1$, although they do on suitably restricted domains of data.

Consider road networks carrying one flux $f$ that is smooth and strictly concave on $[0, 1]$ with $f'' \le -c < 0$, $f(0) = f(1) = 0$ and maximum point $\sigma$, with the flux-maximizing Riemann solver at every junction. The node covers the following results.

1. (**Failure of Lipschitz dependence.**) At a junction $J$ with incoming roads $I_1, I_2$ and outgoing roads $I_3, I_4$, distribution matrix as in the wave-front tracking theorem with $\alpha < \beta$, and a suitable equilibrium configuration at $J$: for every $C > 0$ there are two piecewise-constant initial data, satisfying the equilibrium configuration at $J$, at finite $L^1$ distance from each other, such that the $L^1$ distance between the corresponding solutions increases by the factor $C$.
2. (**A restricted domain.**) For a network with a single such junction, let $D$ be the set of $\bar{\rho} = (\bar{\rho}_1, \dots, \bar{\rho}_4) \in L^\infty \cap L^1(I_1 \times \dots \times I_4)$ with $\bar{\rho}_j \in [0, \sigma]$ for $j = 3, 4$. For every $T > 0$ there is a Lipschitz continuous semigroup $S : [0, T] \times D \to D$ such that, for every $\bar{\rho} \in D$, $\rho(t, x) = S(t, \bar{\rho})(x)$ is an admissible solution with $\rho(0, x) = \bar{\rho}(x)$.

## Remarks

The source's claims beyond the statement above. Bressan et al., Section 3.1: "In general the solution does not depend in a Lipschitz continuous way on the initial condition. A counterexample is given in [41]", where [41] is Coclite–Garavello–Piccoli; and "the existence and well-posedness properties for the Cauchy problem associated to (12) depend on the choice of the nodal conditions", citing Garavello–Piccoli (2009).

## Depends on

- [Wave-front tracking existence on road networks with two-in, two-out junctions](wave-front-tracking-well-posedness-on-networks.md)
- [Coclite–Garavello–Piccoli flux-maximizing Riemann solver at a junction](garavello-piccoli-flux-maximization-solver.md)
- [Road network and weak solution at a junction](road-network-and-weak-entropy-solution-at-junction.md)

## Proof depends on

- [Wave-front tracking existence on road networks with two-in, two-out junctions](wave-front-tracking-well-posedness-on-networks.md)
- [Coclite–Garavello–Piccoli flux-maximizing Riemann solver at a junction](garavello-piccoli-flux-maximization-solver.md)
- [Road network and weak solution at a junction](road-network-and-weak-entropy-solution-at-junction.md)

## Expansion

A full expansion splits this node into: (1) the counterexample to Lipschitz dependence at a junction with two incoming and two outgoing roads, built by shifting a discontinuity and letting it interact repeatedly with the junction (Coclite–Garavello–Piccoli, Lemmas 6.1–6.3, Proposition 6.1); (2) the Lipschitz semigroup on the restricted domain $D$ (Section 6.1, Lemma 6.4, Theorem 6.1); (3) the general existence theorem for Riemann solvers with properties (P1)–(P3) and Lipschitz dependence under property (PS) (Bressan et al., Section 2.1, Theorem 2.12); (4) $L^1$-dissipative admissibility germs for a single flux interface, for which two $\mathcal{G}$-entropy solutions satisfy the $L^1$-contraction property when the germ is definite (Andreianov–Karlsen–Risebro, Definitions 3.1 and 3.8, Theorem 3.11); (5) the junction model with a buffer, whose fluxes are uniquely defined at every time (Herty–Lebacque–Moutari, Section 3 and Lemma 3.1, for one incoming and one outgoing road).

## Sources

- [G. M. Coclite, M. Garavello, and B. Piccoli, Traffic flow on a road network, *SIAM J. Math. Anal.* 36 (2005), 1862–1886](https://doi.org/10.1137/S0036141004402683), Section 6 (Lemmas 6.1–6.4, Proposition 6.1, Section 6.1 and Theorem 6.1) (numbering of the authors' copy).
- [A. Bressan, S. Čanić, M. Garavello, M. Herty, and B. Piccoli, Flows on networks: recent results and perspectives, *EMS Surv. Math. Sci.* 1 (2014), 47–111](https://doi.org/10.4171/EMSS/2), Section 2.1 (properties (P1)–(P3) and (PS), Theorem 2.12) and Section 3.1.
- [B. Andreianov, K. H. Karlsen, and N. H. Risebro, A theory of $L^1$-dissipative solvers for scalar conservation laws with discontinuous flux, *Arch. Ration. Mech. Anal.* 201 (2011), 27–86](https://doi.org/10.1007/s00205-010-0389-4), Definitions 3.1 and 3.8 and Theorem 3.11 (numbering of arXiv:1004.4104v1).
- [M. Herty, J.-P. Lebacque, and S. Moutari, A novel model for intersections of vehicular traffic flow, *Netw. Heterog. Media* 4 (2009), 813–826](https://doi.org/10.3934/nhm.2009.4.813), Section 3 and Lemma 3.1.
