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
- [Is endotactic](strongly-endotactic-permanence/is-endotactic.md)

## Proof depends on

- [Is essential](strongly-endotactic-permanence/is-essential.md)
- [In support](strongly-endotactic-permanence/in-support.md)
- [Dominant source-monomial directional estimate](dominant-source-monomial-directional-estimate.md)

## Expansion

1. Define the polygon boundary $\mathcal P(\alpha)$ of the source's Section 5, for $\alpha$ in the source's interval $(0,\alpha_0)$, by its conditions (P1)–(P5) and (P*).
2. Prove that $\mathcal P(\alpha)$ exists and is the boundary of a convex polygon, that it varies continuously with $\alpha$, and that the convex hulls $\operatorname{conv}(\mathcal P(\alpha))$ decrease in $\alpha$ and cover $\mathbb R^2_{>0}$ (Section 5, equation (5.1)).
3. Prove the uniform positive directional estimate on a compact region of $\mathbb R^2_{>0}$ that the proof of Theorem 6.4 obtains by modifying the [dominant source-monomial directional estimate](dominant-source-monomial-directional-estimate.md) (Section 6.2).
4. Prove that $\operatorname{conv}(\mathcal P(\alpha_0))$ is forward invariant and that every trajectory with positive initial condition eventually enters it (Section 6.2, proof of Theorem 6.4).
5. Define the subgradient and strict continuity, and prove the generalized mean value theorem and the chain rule used in the proof of Theorem 6.4: R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen Wissenschaften 317, Springer, 1998, Definitions 8.3 and 9.1 and Theorems 10.48 and 10.6.
## Sources

- G. Craciun, F. Nazarov and C. Pantea, Persistence and permanence of mass-action and power-law dynamical systems, SIAM J. Appl. Math. 73 (2013), 305–329, Theorem 6.4. <https://arxiv.org/abs/1010.3050>
