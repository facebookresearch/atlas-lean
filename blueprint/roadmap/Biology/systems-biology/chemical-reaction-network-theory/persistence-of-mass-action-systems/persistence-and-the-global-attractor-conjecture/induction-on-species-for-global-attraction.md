# Induction on species for global attraction

This page concerns Horn's global attractor conjecture for complex balanced mass-action systems. It asks what persistence of tempered weakly reversible systems with at most $n$ species gives for the conjecture for systems with one more species.

**Setting.** A reaction network on a finite species set $S$ has complexes $y \in \mathbb Z^S_{\ge0}$ and reactions $y \to y'$ between them. A mass-action system gives each reaction $r$, written $y_r \to y'_r$, a rate constant $k_r > 0$. It has the ODE $\dot x = \sum_r k_r\, x^{y_r}(y'_r-y_r)$ on $\mathbb R^S_{>0}$, where $x^{y}=\prod_{s\in S}x_s^{y_s}$. The *stoichiometric subspace* $H$ is the span of the reaction vectors $y'_r-y_r$. A system is *complex balanced* if it has a positive equilibrium at which, for every complex, the total rate of the reactions out of it equals the total rate of the reactions into it. Such a system has exactly one positive equilibrium in each stoichiometric compatibility class. The global attractor conjecture (Conjecture 6.1 of the source) asserts the following. For every complex balanced mass-action system and every strictly positive initial condition $x^0$, the unique positive equilibrium of the stoichiometric compatibility class $\mathcal P=(x^0+H)\cap\mathbb R^S_{\ge0}$ attracts every trajectory that starts in the relative interior of $\mathcal P$. Boundary points of $\mathcal P$ need not be attracted. For example, for $2A\rightleftharpoons A+B$ every point where the concentration $c_A$ of $A$ is $0$ is an equilibrium.

Consider a *confined* reaction system: the mass-action dynamics restricted to one invariant polyhedron (a stoichiometric compatibility class), with each rate constant ranging over a compact positive interval (a *tempering*). This gives a differential inclusion, the mass-action inclusion, rather than a single ODE. Push the inclusion forward to the open hypercube $(0,1)^S$ by an order-preserving diffeomorphism. The inclusion is *persistent* if the closure of every trajectory in $[0,1]^S$ is disjoint from the boundary $\partial[0,1]^S$, so that no species tends to $0$ or to infinity. The *origin* is the vertex $0$ of $[0,1]^S$. The inclusion is *repelled by the origin* if the following holds. For every open $O_1$ that contains the origin, there is an open $O_2 \subseteq O_1$ that contains the origin, such that every trajectory starting outside $O_1$ never enters $O_2$. A network is *weakly reversible* if each connected component of its reaction graph (complexes as vertices, reactions as directed edges) is strongly connected.

**Theorem.** Let $n$ be a positive integer. If, for every confined weakly reversible system with at most $n$ species, the mass-action inclusion is persistent and repelled by the origin, then the global attractor conjecture holds for complex balanced systems with at most $n+1$ species.

## Depends on

- [Complex-balanced concentrations](../../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/is-complex-balanced.md)
- [Horn–Jackson: one equilibrium per compatibility class](../../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/exists-unique-equilibrium-of-is-complex.md)
- [Weakly reversible reaction network](../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)

## Proof depends on

- [The pseudo-Helmholtz function does not increase along solutions](../../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/antitone-on-pseudo-helmholtz.md)
- [Equality in the Horn–Jackson inequality](../../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/helmholtz-rate-eq-zero-iff.md)
- [Projection argument for vertexical families](projection-argument-for-vertexical-families.md)
- [Vertexical families of confined reaction systems](vertexical-families-of-confined-reaction-systems.md)

## Expansion

Persistence can be proved by induction on the number of species, with the only genuinely new input at each step being the behaviour near the corners (vertices) of the hypercube. For complex balanced systems, persistence implies global convergence because the pseudo-Helmholtz free energy is a strict Lyapunov function with a unique positive equilibrium per compatibility class, so boundary omega-limit points are the only obstruction.

## Sources

- Manoj Gopalkrishnan, Ezra Miller and Anne Shiu, "A Projection Argument for Differential Inclusions, with Applications to Persistence of Mass-Action Kinetics", Symmetry, Integrability and Geometry: Methods and Applications 9 (2013), 025, <https://doi.org/10.3842/sigma.2013.025>; numbering as in arXiv:1208.0874: Theorem 6.8.
