# Permanence of two-species endotactic mass-action systems

Every [$\kappa$-variable mass-action system](kappa-variable-mass-action-system.md) whose reaction network has two species and is [endotactic](strongly-endotactic-permanence/is-endotactic.md) is [permanent](permanent-kappa-variable-mass-action-system.md). The source's Definition 4.3 states the endotactic condition with the [$v$-essential](strongly-endotactic-permanence/is-essential.md) reactions and the support taken at the minimum of $z\cdot v$ over their source complexes; this is the linked condition, where the [support](strongly-endotactic-permanence/in-support.md) is taken at the maximum of $\langle w,y\rangle$, with $w=-v$.

Precisely, let $S\subseteq\mathbb R^2$ be its [stoichiometric subspace](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md). For each [stoichiometric compatibility class](stoichiometric-compatibility-class.md) $\Sigma=(c^0+S)\cap\mathbb R_{\geq0}^2$ there is $\epsilon_\Sigma>0$ such that every forward concentration trajectory $c(t)=(c_1(t),c_2(t))$ with $c(0)\in\Sigma\cap\mathbb R_{>0}^2$ satisfies

$$
\epsilon_\Sigma<\liminf_{t\to\infty}c_i(t)
\quad\text{and}\quad
\limsup_{t\to\infty}c_i(t)<1/\epsilon_\Sigma
\qquad(i=1,2).
$$

Equivalently in the source's [compact-set formulation](permanence-on-a-forward-invariant-set.md), for every class meeting $\mathbb R_{>0}^2$ there is one compact set $K_\Sigma\subset\Sigma\cap\mathbb R_{>0}^2$ such that each trajectory with positive initial condition in that class has a time $T\geq0$ for which $c(t)\in K_\Sigma$ for all $t\geq T$.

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

G. Craciun, F. Nazarov and C. Pantea, *Persistence and permanence of mass-action and power-law dynamical systems*, SIAM J. Appl. Math. 73 (2013), 305–329, DOI [10.1137/100812355](https://doi.org/10.1137/100812355). Locators refer to the [arXiv copy](https://arxiv.org/abs/1010.3050).

Section 6.2, Theorem 6.4 and its proof, PDF pp. 17–18; Section 2.3, Definitions 2.9–2.10, PDF p. 5:

> Any two-species endotactic $\kappa$-variable reaction system is permanent.
