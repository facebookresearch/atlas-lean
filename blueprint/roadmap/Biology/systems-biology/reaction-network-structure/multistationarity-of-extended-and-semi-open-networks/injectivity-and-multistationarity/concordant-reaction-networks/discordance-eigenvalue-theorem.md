# Discordance eigenvalue theorem

This page asks what discordance of a reaction network, or of its fully open extension, implies for the positive equilibria that some differentiably monotonic kinetics can give the network. The network's reaction vectors are assumed to be positively dependent.

**Setting.** Reaction networks and concordance are as in the injectivity characterization listed under Depends on. A network has species $\mathscr{S}$ and reactions $y \to y'$ in $\mathscr{R}$, where $\operatorname{supp} y$ is the set of species $s$ with $y_s > 0$; its stoichiometric subspace $S$ is the span of the reaction vectors $y' - y$. A kinetics $\mathscr{K}$ gives each reaction a rate $\mathscr{K}_{y\to y'}(c) \ge 0$ at each composition $c \in \mathbb{R}^{\mathscr{S}}_{\ge 0}$, positive exactly when $\operatorname{supp} y \subset \operatorname{supp} c$; the species formation rate is $f(c) = \sum_{y\to y'} \mathscr{K}_{y\to y'}(c)(y' - y) \in S$, and $c$ is an equilibrium if $f(c) = 0$. A composition $c$ is positive if $c_s > 0$ for every species $s$. With $L\alpha = \sum_{y\to y'} \alpha_{y\to y'}(y' - y)$ for $\alpha \in \mathbb{R}^{\mathscr{R}}$, a network is *concordant* if there are no $\alpha \in \ker L$ and nonzero $\sigma \in S$ such that, for every reaction $y \to y'$, either $\alpha_{y\to y'} \neq 0$ and some $s \in \operatorname{supp} y$ has $\sigma_s$ of the sign of $\alpha_{y\to y'}$, or $\alpha_{y\to y'} = 0$ and the numbers $\sigma_s$, $s \in \operatorname{supp} y$, are all zero or include two of opposite sign; it is *discordant* otherwise. Its *fully open extension* adds the inflow and outflow reactions $0 \rightleftarrows s$ for every species $s$. The kinetics is *differentiably monotonic* at $c^*$ if each rate is differentiable there with $\partial \mathscr{K}_{y\to y'}/\partial c_s > 0$ for $s \in \operatorname{supp} y$ and $=0$ otherwise; a *differentiably monotonic kinetics* is differentiably monotonic at every positive composition. At a positive equilibrium $c^*$ the derivative of $f$ restricts to a linear map $df(c^*) : S \to S$; the equilibrium is *degenerate* if $df(c^*)$ is singular, and *unstable* if it is not stable for the dynamics $\dot c = f(c)$, as happens when $df(c^*)$ has a positive real eigenvalue.

**Theorem.** Let the network have *positively dependent* reaction vectors: there are positive numbers $\kappa_{y\to y'}$ with $\sum_{y\to y'}\kappa_{y\to y'}(y' - y) = 0$. If it is discordant, some differentiably monotonic kinetics gives a positive degenerate equilibrium. If its fully open extension is discordant, some differentiably monotonic kinetics gives an unstable positive equilibrium.

## Depends on

- [Concordance characterizes injectivity under all weakly monotonic kinetics](concordance-characterizes-injectivity-under-weakly-monotonic-kinetics.md)

## Proof depends on

None.

## Sources

- Guy Shinar and Martin Feinberg, "Concordant chemical reaction networks", Mathematical Biosciences 240 (2012), 92–113, <https://doi.org/10.1016/j.mbs.2012.05.004>; numbering as in arXiv:1109.2923: Theorem 8.1 (Section 8).
