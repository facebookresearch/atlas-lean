# Weakly reversible discordance allows instability

This page asks whether a weakly reversible reaction network that is not concordant can be given a differentiably monotonic kinetics under which some positive equilibrium is unstable.

**Setting.** Reaction networks and concordance are as in the injectivity characterization listed under Depends on. A network has species $\mathscr{S}$ and reactions $y \to y'$ in $\mathscr{R}$, where $\operatorname{supp} y$ is the set of species $s$ with $y_s > 0$; its stoichiometric subspace $S$ is the span of the reaction vectors $y' - y$. A kinetics $\mathscr{K}$ gives each reaction a rate $\mathscr{K}_{y\to y'}(c) \ge 0$ at each composition $c \in \mathbb{R}^{\mathscr{S}}_{\ge 0}$, positive exactly when $\operatorname{supp} y \subset \operatorname{supp} c$; the species formation rate is $f(c) = \sum_{y\to y'} \mathscr{K}_{y\to y'}(c)(y' - y) \in S$, and $c$ is an equilibrium if $f(c) = 0$. A composition $c$ is positive if $c_s > 0$ for every species $s$. With $L\alpha = \sum_{y\to y'} \alpha_{y\to y'}(y' - y)$ for $\alpha \in \mathbb{R}^{\mathscr{R}}$, a network is *concordant* if there are no $\alpha \in \ker L$ and nonzero $\sigma \in S$ such that, for every reaction $y \to y'$, either $\alpha_{y\to y'} \neq 0$ and some $s \in \operatorname{supp} y$ has $\sigma_s$ of the sign of $\alpha_{y\to y'}$, or $\alpha_{y\to y'} = 0$ and the numbers $\sigma_s$, $s \in \operatorname{supp} y$, are all zero or include two of opposite sign; it is *discordant* otherwise. A network is *weakly reversible* if every reaction lies on a directed cycle of the reaction graph. A kinetics is *differentiably monotonic* if at every positive composition $c^*$ each rate is differentiable with $\partial \mathscr{K}_{y\to y'}/\partial c_s > 0$ for $s \in \operatorname{supp} y$ and $=0$ otherwise. An equilibrium is *unstable* if it is not stable for the dynamics $\dot c = f(c)$.

**Theorem.** Every weakly reversible discordant network admits a differentiably monotonic kinetics with a positive unstable equilibrium.

## Depends on

- [Concordance characterizes injectivity under all weakly monotonic kinetics](concordance-characterizes-injectivity-under-weakly-monotonic-kinetics.md)
- [Weakly reversible reaction network](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)

## Proof depends on

- [Discordance eigenvalue theorem](discordance-eigenvalue-theorem.md)
- [Concordance of normal networks from extensions](concordance-of-normal-networks-from-extensions.md)

## Sources

- Guy Shinar and Martin Feinberg, "Concordant chemical reaction networks", Mathematical Biosciences 240 (2012), 92–113, <https://doi.org/10.1016/j.mbs.2012.05.004>; numbering as in arXiv:1109.2923: Corollary 8.3 (Section 8).
