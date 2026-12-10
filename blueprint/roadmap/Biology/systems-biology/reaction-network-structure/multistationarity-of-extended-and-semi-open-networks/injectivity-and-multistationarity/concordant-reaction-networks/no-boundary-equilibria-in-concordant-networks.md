# No boundary equilibria in concordant networks

This page concerns the species formation rate on the boundary of a nontrivial stoichiometric compatibility class of a weakly reversible concordant reaction network, taken with any kinetics. It asks whether a boundary composition can be an equilibrium.

**Setting.** Reaction networks, concordance and kinetics are as in the injectivity characterization listed under Depends on. A network has species $\mathscr{S}$ and reactions $y \to y'$ in $\mathscr{R}$, where $\operatorname{supp} y$ is the set of species $s$ with $y_s > 0$; its stoichiometric subspace $S$ is the span of the reaction vectors $y' - y$. A kinetics $\mathscr{K}$ gives each reaction a rate $\mathscr{K}_{y\to y'}(c) \ge 0$ at each composition $c \in \mathbb{R}^{\mathscr{S}}_{\ge 0}$, positive exactly when $\operatorname{supp} y \subset \operatorname{supp} c$; the species formation rate is $f(c) = \sum_{y\to y'} \mathscr{K}_{y\to y'}(c)(y' - y) \in S$, and $c$ is an equilibrium if $f(c) = 0$. A composition $c$ is positive if $c_s > 0$ for every species $s$. With $L\alpha = \sum_{y\to y'} \alpha_{y\to y'}(y' - y)$ for $\alpha \in \mathbb{R}^{\mathscr{R}}$, the network is *concordant* if there are no $\alpha \in \ker L$ and nonzero $\sigma \in S$ such that, for every reaction $y \to y'$, either $\alpha_{y\to y'} \neq 0$ and some $s \in \operatorname{supp} y$ has $\sigma_s$ of the sign of $\alpha_{y\to y'}$, or $\alpha_{y\to y'} = 0$ and the numbers $\sigma_s$, $s \in \operatorname{supp} y$, are all zero or include two of opposite sign. A network is *weakly reversible* if every reaction lies on a directed cycle of the reaction graph. The stoichiometric compatibility class of a composition $c$ is $(c + S) \cap \mathbb{R}^{\mathscr{S}}_{\ge 0}$; it is *nontrivial* if it contains a positive composition, and its *boundary* consists of its compositions with at least one zero entry. At a composition $c$, a species $s$ is *absent* if $c_s = 0$, and it is produced at strictly positive rate if $f_s(c) > 0$.

**Theorem.** Let the network be weakly reversible and concordant, taken with any kinetics. No composition on the boundary of a nontrivial stoichiometric compatibility class is an equilibrium; at each such composition some absent species is produced at strictly positive rate.

## Depends on

- [Concordance characterizes injectivity under all weakly monotonic kinetics](concordance-characterizes-injectivity-under-weakly-monotonic-kinetics.md)
- [Weakly reversible reaction network](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)

## Proof depends on

None.

## Expansion

On the boundary, weak reversibility plus concordance rules out "reaction-transitive" boundary compositions, so absent species are always replenished.

## Sources

- Guy Shinar and Martin Feinberg, "Concordant chemical reaction networks", Mathematical Biosciences 240 (2012), 92–113, <https://doi.org/10.1016/j.mbs.2012.05.004>; numbering as in arXiv:1109.2923: Corollary 6.4 (Section 6).
