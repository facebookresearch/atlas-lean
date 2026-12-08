# Eigenvalue theorem for concordant networks

This page concerns the derivative of the species formation rate at a positive composition where the kinetics is differentiably monotonic. It asks what concordance of a network, or of its fully open extension, says about the eigenvalues of that derivative.

**Setting.** Reaction networks and concordance are as in the injectivity characterization listed under Depends on. A network has species $\mathscr{S}$ and reactions $y \to y'$ in $\mathscr{R}$, where $\operatorname{supp} y$ is the set of species $s$ with $y_s > 0$; its stoichiometric subspace $S$ is the span of the reaction vectors $y' - y$. A kinetics $\mathscr{K}$ gives each reaction a rate $\mathscr{K}_{y\to y'}(c) \ge 0$ at each composition $c \in \mathbb{R}^{\mathscr{S}}_{\ge 0}$, positive exactly when $\operatorname{supp} y \subset \operatorname{supp} c$; the species formation rate is $f(c) = \sum_{y\to y'} \mathscr{K}_{y\to y'}(c)(y' - y) \in S$. A composition $c$ is positive if $c_s > 0$ for every species $s$. With $L\alpha = \sum_{y\to y'} \alpha_{y\to y'}(y' - y)$ for $\alpha \in \mathbb{R}^{\mathscr{R}}$, the network is *concordant* if there are no $\alpha \in \ker L$ and nonzero $\sigma \in S$ such that, for every reaction $y \to y'$, either $\alpha_{y\to y'} \neq 0$ and some $s \in \operatorname{supp} y$ has $\sigma_s$ of the sign of $\alpha_{y\to y'}$, or $\alpha_{y\to y'} = 0$ and the numbers $\sigma_s$, $s \in \operatorname{supp} y$, are all zero or include two of opposite sign. Its *fully open extension* adds the inflow and outflow reactions $0 \rightleftarrows s$ for every species $s$. The kinetics is *differentiably monotonic* at $c^*$ if each rate is differentiable there with $\partial \mathscr{K}_{y\to y'}/\partial c_s > 0$ for $s \in \operatorname{supp} y$ and $=0$ otherwise. Since $f$ takes values in $S$, its derivative at a positive $c^*$ restricts to a linear map $df(c^*) : S \to S$.

**Theorem.** Let the kinetics be differentiably monotonic at a positive $c^*$ and $df(c^*) : S \to S$ the derivative of the species formation rate. If the network is concordant, $df(c^*)$ is nonsingular. If the fully open extension is concordant, $df(c^*)$ has no positive real eigenvalue.

## Depends on

- [Concordance characterizes injectivity under all weakly monotonic kinetics](concordance-characterizes-injectivity-under-weakly-monotonic-kinetics.md)

## Proof depends on

None.

## Expansion

Concordance excludes sign-compatible pairs $(\alpha,\sigma)$ with $L\alpha = 0$; at a differentiably monotonic composition $df(c^*)\sigma = L\alpha$ with $\alpha$ the induced rate changes, so a kernel vector of $df(c^*)$ would be a discordance witness. Positive real eigenvalues $\lambda$ correspond to $df(c^*)\sigma = \lambda\sigma$, which can be absorbed into the outflow reactions of the fully open extension, giving the eigenvalue statement.

## Sources

- Guy Shinar and Martin Feinberg, "Concordant chemical reaction networks", Mathematical Biosciences 240 (2012), 92–113, <https://doi.org/10.1016/j.mbs.2012.05.004>; numbering as in arXiv:1109.2923: Theorem 7.4 (Section 7).
