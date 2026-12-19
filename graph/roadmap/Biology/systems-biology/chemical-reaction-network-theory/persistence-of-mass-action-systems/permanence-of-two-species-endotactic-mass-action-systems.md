# Permanence of two-species endotactic mass-action systems

A reaction network is endotactic if for every direction $v$ the following holds (Definition 4.3 of the source): first discard the reactions $y \to y'$ orthogonal to $v$, that is, with $\langle v, y' - y\rangle = 0$; then every remaining reaction whose source complex is maximal in the direction $v$ among the sources of the remaining reactions satisfies $\langle v, y' - y\rangle < 0$. Discarding the orthogonal reactions first matters, since otherwise an extreme reaction tangential to $v$ could hide an outward-pointing reaction from the test. A $\kappa$-variable mass-action system (Definition 2.6 of the source) is a mass-action system whose rate constants are given by a piecewise differentiable $\kappa : [0, \infty) \to (\eta, 1/\eta)^{\mathcal R}$ for some $0 < \eta < 1$, where $\mathcal R$ is the set of reactions. Craciun, Nazarov and Pantea (2013, Theorem 6.4) prove that every two-species endotactic $\kappa$-variable mass-action system is permanent in the sense of their Definitions 2.9 and 2.10: for each stoichiometric compatibility class $S$ meeting the open positive orthant there is a compact set $K$ contained in the intersection of $S$ with the open positive orthant such that every trajectory starting in that intersection eventually enters $K$ and never leaves. The compact set is chosen for the compatibility class, before the trajectory, not separately for each initial condition. The same paper proves the global attractor conjecture for complex-balanced systems with three species (its Theorem 7.2); that result is a separate statement and is not claimed here.

## Depends on

- [Chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)
- [Stoichiometric subspace](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)
- [Stoichiometric compatibility class](stoichiometric-compatibility-class.md)
- [Stoichiometric compatibility classes are forward invariant](stoichiometric-compatibility-classes-are-forward-invariant.md)
- [$\kappa$-variable mass-action system](kappa-variable-mass-action-system.md)
- [Permanence on a forward invariant set](permanence-on-a-forward-invariant-set.md)
- [Permanent $\kappa$-variable mass-action system](permanent-kappa-variable-mass-action-system.md)

## Proof depends on

- [Dominant source-monomial directional estimate](dominant-source-monomial-directional-estimate.md)
- [Permanence polygon level](permanence-polygon-level.md)
- [Linear growth of the permanence polygon level](linear-growth-of-the-permanence-polygon-level.md)

## Expansion

- Define the polygon boundary $\mathcal P(\alpha)$, for $\alpha\in(0,\alpha_0)$, by conditions (P1)–(P5) and (P*) (§5).
- Prove that $\mathcal P(\alpha)$ exists and is the boundary of a convex polygon, that it varies continuously with $\alpha$, and that the convex hulls $\operatorname{conv}(\mathcal P(\alpha))$ decrease in $\alpha$ and cover $\mathbb R^2_{>0}$ (Section 5, equation (5.1)).
- Let $\Phi(x,y)=\alpha$ for $(x,y)\in\mathcal P(\alpha)$, and let $\Phi_1,\Phi_2$ be the smooth functions that define $\Phi$ on the two sides of a fractional index curve. On the compact region $K$ swept out by the chosen polygon levels, where the vector field crosses both local branches strictly inward, establish a uniform lower bound: find $\zeta>0$ such that $\nabla\Phi_1(c(t))\cdot\dot c(t)>\zeta$ and $\nabla\Phi_2(c(t))\cdot\dot c(t)>\zeta$ whenever $c(t)\in K$ (§6.2, proof of Theorem 6.4).
- Define the subgradient (Rockafellar and Wets, Definition 8.3).
- Define strict continuity (Rockafellar and Wets, Definition 9.1).
- Prove that if $\varphi:[0,t]\to\mathbb R$ is strictly continuous, then $\varphi(t)-\varphi(0)=s\,t$ for some $\tau\in(0,t)$ and some $s$ in the convex hull of $\partial\varphi(\tau)$ (Rockafellar and Wets, Theorem 10.48).
- Prove that if $\Phi$ is strictly continuous and $c$ is a smooth curve, then $\partial(\Phi\circ c)(t)\subseteq\{v\cdot\dot c(t)\mid v\in\partial\Phi(c(t))\}$ (Rockafellar and Wets, Theorem 10.6).

## Sources

- G. Craciun, F. Nazarov and C. Pantea, Persistence and permanence of mass-action and power-law dynamical systems, SIAM J. Appl. Math. 73 (2013), 305–329, Theorem 6.4. <https://arxiv.org/abs/1010.3050>
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen Wissenschaften 317, Springer, 1998, Definitions 8.3 and 9.1, Theorems 10.6 and 10.48.
