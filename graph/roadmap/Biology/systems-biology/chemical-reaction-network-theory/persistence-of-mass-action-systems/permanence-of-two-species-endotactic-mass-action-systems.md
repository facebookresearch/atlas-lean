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
- The source's Section 5 construction, conditions (P1)–(P5) and (P*), and the nested covering family in equation (5.1).
- The source's Theorem 6.4 proof: forward invariance of the polygon hulls, the polygon-level function $\Phi$, and the asserted uniform positive directional estimate on the compact region used in its contradiction argument.
- The subgradient definition, strict continuity, generalized mean value theorem and chain rule cited in that proof as Definitions 8.3 and 9.1 and Theorems 10.48 and 10.6 of R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen Wissenschaften 317, Springer, 1998.

## Expansion

Notation used below and in the remarks: $\mathcal P(\alpha)$ denotes the polygon boundary constructed in the source's Section 5, $\operatorname{conv}(\mathcal P(\alpha))$ its convex hull, and $\alpha_0>0$ the parameter bound used there; the forward trajectory starting at concentration $c(0)$ is denoted by $T(c(0))$.

1. State the Section 5 polygon construction as a precise definition and put its existence, convexity, continuity, decreasing hulls and covering property in separate results. Resolve the source's incompatible specifications: its initial vertex is $A_1=(\alpha,\alpha^{s_{.5}})$ with $s_{.5}<0$, whereas it later asserts $\lim_{\alpha\to0}A_i=(0,0)$ for its vertices $A_i$. Specify the cases where the source-comparison sets in (P5) are empty; the source gives no empty-minimum or empty-maximum convention.
2. State forward invariance and eventual entry into $\operatorname{conv}(\mathcal P(\alpha_0))$ as separate results after the polygon construction has precise hypotheses. Theorem 6.4's proof uses a modification of Lemma 6.1 to assert a uniform positive estimate; that modification is not stated as a separate result in the source. Identify its precise compact-region hypotheses rather than asserting positivity on every compact subset of the positive quadrant.
3. Identify and source the nonsmooth-analysis prerequisites cited in Theorem 6.4's proof from R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen Wissenschaften 317, Springer, 1998 (Definitions 8.3 and 9.1, Theorems 10.48 and 10.6). Give the polygon-level function and the hypotheses for those prerequisites separate statements.

## Remarks

The source's claims beyond the statement above.

> Finally, let us remark that $P(\alpha)$ varies continuously with $\alpha$ and $conv({\cal P}(\alpha))$ is decreasing in $\alpha\in(0,\alpha_0)$ and is a cover of $\mathbb R_{>0}^2:$

— Section 5, immediately before equation (5.1), arXiv PDF pp. 10–13.

> We will show that the trajectory $T(c(0))$ eventually ends up in $conv({\cal P}(\alpha_0)).$

— Section 6.2, proof of Theorem 6.4, arXiv PDF pp. 17–18.

## Sources

- G. Craciun, F. Nazarov and C. Pantea, Persistence and permanence of mass-action and power-law dynamical systems, SIAM J. Appl. Math. 73 (2013), 305–329, Theorem 6.4. <https://arxiv.org/abs/1010.3050>

G. Craciun, F. Nazarov and C. Pantea, *Persistence and permanence of mass-action and power-law dynamical systems*, SIAM J. Appl. Math. 73 (2013), 305–329, DOI [10.1137/100812355](https://doi.org/10.1137/100812355). Locators refer to the [arXiv copy](https://arxiv.org/abs/1010.3050).

Section 6.2, Theorem 6.4 and its proof, PDF pp. 17–18; Section 2.3, Definitions 2.9–2.10, PDF p. 5:

> Any two-species endotactic $\kappa$-variable reaction system is permanent.
