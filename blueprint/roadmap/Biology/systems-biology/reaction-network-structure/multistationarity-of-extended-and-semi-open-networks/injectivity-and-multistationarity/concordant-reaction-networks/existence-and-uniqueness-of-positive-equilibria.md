# Existence and uniqueness of positive equilibria

This page asks when every nontrivial stoichiometric compatibility class of a reaction network contains a positive equilibrium, and when that equilibrium is the only one in its class. The setting is conservative, weakly reversible, concordant networks with continuous or weakly monotonic kinetics.

**Setting.** Reaction networks, concordance and weakly monotonic kinetics are as in the injectivity characterization listed under Depends on. A network has species $\mathscr{S}$ and reactions $y \to y'$ in $\mathscr{R}$, where $\operatorname{supp} y$ is the set of species $s$ with $y_s > 0$; its stoichiometric subspace $S$ is the span of the reaction vectors $y' - y$. A kinetics $\mathscr{K}$ gives each reaction a rate $\mathscr{K}_{y\to y'}(c) \ge 0$ at each composition $c \in \mathbb{R}^{\mathscr{S}}_{\ge 0}$, positive exactly when $\operatorname{supp} y \subset \operatorname{supp} c$; the species formation rate is $f(c) = \sum_{y\to y'} \mathscr{K}_{y\to y'}(c)(y' - y) \in S$, and $c$ is an equilibrium if $f(c) = 0$. A composition $c$ is positive if $c_s > 0$ for every species $s$. With $L\alpha = \sum_{y\to y'} \alpha_{y\to y'}(y' - y)$ for $\alpha \in \mathbb{R}^{\mathscr{R}}$, the network is *concordant* if there are no $\alpha \in \ker L$ and nonzero $\sigma \in S$ such that, for every reaction $y \to y'$, either $\alpha_{y\to y'} \neq 0$ and some $s \in \operatorname{supp} y$ has $\sigma_s$ of the sign of $\alpha_{y\to y'}$, or $\alpha_{y\to y'} = 0$ and the numbers $\sigma_s$, $s \in \operatorname{supp} y$, are all zero or include two of opposite sign. A network is *weakly reversible* if every reaction lies on a directed cycle of the reaction graph, and *conservative* if $S^\perp$ contains a strictly positive vector. The stoichiometric compatibility class of a composition $c$ is $(c + S) \cap \mathbb{R}^{\mathscr{S}}_{\ge 0}$; it is *nontrivial* if it contains a positive composition. The kinetics is *continuous* if every rate function $\mathscr{K}_{y\to y'}$ is continuous, and *weakly monotonic* if, for all compositions $c^*, c^{**}$ and every reaction $y \to y'$, $\mathscr{K}_{y\to y'}(c^{**}) > \mathscr{K}_{y\to y'}(c^*)$ implies $c^{**}_s > c^*_s$ for some $s \in \operatorname{supp} y$, and $\mathscr{K}_{y\to y'}(c^{**}) = \mathscr{K}_{y\to y'}(c^*)$ implies that either $c^{**}_s = c^*_s$ for all $s \in \operatorname{supp} y$ or there are $s, s' \in \operatorname{supp} y$ with $c^{**}_s > c^*_s$ and $c^{**}_{s'} < c^*_{s'}$.

**Theorem.** Let the network be weakly reversible and concordant. If moreover the network is conservative and the kinetics is continuous, each nontrivial stoichiometric compatibility class contains a positive equilibrium; if the kinetics is also weakly monotonic, that equilibrium is the only equilibrium in the class.

## Depends on

- [Concordance characterizes injectivity under all weakly monotonic kinetics](concordance-characterizes-injectivity-under-weakly-monotonic-kinetics.md)
- [Weakly reversible reaction network](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)

## Proof depends on

- [No boundary equilibria in concordant networks](no-boundary-equilibria-in-concordant-networks.md)

## Expansion

On the boundary, absent species are always replenished; combined with a Brouwer fixed-point argument on compact compatibility classes of a conservative network this yields existence, and injectivity yields uniqueness.

## Sources

- Guy Shinar and Martin Feinberg, "Concordant chemical reaction networks", Mathematical Biosciences 240 (2012), 92–113, <https://doi.org/10.1016/j.mbs.2012.05.004>; numbering as in arXiv:1109.2923: Theorem 6.7 (Section 6).
