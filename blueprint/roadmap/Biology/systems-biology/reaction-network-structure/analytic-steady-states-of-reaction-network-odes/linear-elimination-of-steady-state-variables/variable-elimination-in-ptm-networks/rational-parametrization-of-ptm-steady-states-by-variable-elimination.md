# Rational parametrization of PTM steady states by variable elimination

**Setting.** A post-translational modification (PTM) system with mass-action kinetics has *substrates* $\mathcal S = \{S_1,\dots,S_N\}$ (modification states of proteins and the enzymes acting on them) and *intermediate complexes* $\mathcal Y = \{Y_1,\dots,Y_P\}$. Every reaction either joins two substrates into an intermediate ($S_i + S_j \to Y_k$), converts intermediates into each other, or releases substrates from an intermediate ($Y_k \to S_i + S_j$); substrates may also interconvert directly. Write $\mathcal K$ for the rate constants and call a rational function *S-positive* if it is a ratio of polynomials with positive coefficients. Conservation laws fix total amounts $\bar S_l$. The *intermediate graph* $\widehat G_{\mathcal Y}$ is the directed graph on $\mathcal Y \cup \{*\}$ with an edge $Y_k \to Y_v$ for each reaction $Y_k \to Y_v$, an edge $Y_k \to *$ if $Y_k \to S_i + S_j$ for some $i, j$, and an edge $* \to Y_k$ if $S_i + S_j \to Y_k$ for some $i, j$.

**Theorem.**

1. *(Intermediates.)* $\dot Y_k = 0$ for all $k$ if and only if

    $$Y_k = \sum_{i \le j}\mu^k_{i,j}\,S_iS_j$$

    with each $\mu^k_{i,j} \in \mathbb R(\mathcal K)$ zero or S-positive; when $\widehat G_{\mathcal Y}$ is strongly connected, $\mu^k_{i,j} \ne 0$ exactly when $S_i + S_j$ ultimately reacts to $Y_k$.

2. *(Substrates.)* Call substrates $S_i,S_j$ *1-linked* if one converts directly into the other, a substrate and an intermediate 1-linked if $S_i+S_j\to Y_k$ or $Y_k\to S_i+S_j$ for some $j$ (possibly $j=i$), and two intermediates 1-linked if one converts directly into the other; $S_i$ and $S_j$ *interact* if $S_i+S_j$ reacts to or from an intermediate. For nonempty $\mathcal S_\alpha\subseteq\mathcal S$ let $\mathcal Y_\alpha$ be the smallest set of intermediates containing every intermediate 1-linked to a member of $\mathcal S_\alpha$ or of $\mathcal Y_\alpha$. $\mathcal S_\alpha$ is a *cut* if no two of its members (one of them repeated allowed) interact, it contains every substrate 1-linked to one of its members, and whenever interacting $S_i,S_j$ are 1-linked to some $Y_k\in\mathcal Y_\alpha$, one of them lies in $\mathcal S_\alpha$. For a cut, the equations $\dot S_i = 0$, $S_i \in \mathcal S_\alpha$, become after substituting item 1 a linear system $B\,s_\alpha = 0$ in the vector $s_\alpha$ of cut concentrations, with $B$ having entries in $\mathbb R(\mathcal K)[\mathcal S_\alpha^c]$ and zero column sums; the *cut graph* $G_{\mathcal S_\alpha}$ is the directed graph on $\mathcal S_\alpha$ with an edge $S_j \to S_i$ whenever $B_{ij} \ne 0$, $i \ne j$, so that $B$ is its Laplacian. Suppose there is a cut $\mathcal S_\alpha$ and that each connected component of $G_{\mathcal S_\alpha}$ has a rooted spanning tree (a spanning tree all of whose edges are directed towards one node). Then at steady state every $S_j \in \mathcal S_\alpha$ is a zero or S-positive rational function of $\mathcal S_\alpha^c$, and the non-negative steady states with prescribed total amounts and positive values on $\mathcal S_\alpha^c$ are in one-to-one correspondence with the positive solutions of a reduced polynomial system in the variables $\mathcal S_\alpha^c$ alone.
3. If $\widehat G_{\mathcal Y}$ is strongly connected and every substrate lies in some cut $\mathcal S_\alpha$ whose cut graph $G_{\mathcal S_\alpha}$ is strongly connected, then no steady state with positive total amounts (every conservation law of the cut components taking a positive value) has a vanishing substrate or intermediate concentration. The source's Corollary 3.21 prints this without the positivity qualifier, but its proof uses Proposition 3.15, which assumes total amounts $\bar S_l > 0$; without it the zero state is a counterexample.

## Depends on

- [Mass-action vector field](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Expansion

For fixed substrate concentrations the intermediates enter the dynamics linearly, so their steady-state equations form a linear system governed by a graph Laplacian; the matrix-tree theorem expresses the solution as sums over spanning trees, hence with positive coefficients. The same argument applied to a cut of substrates, whose equations are linear in the cut variables, eliminates them as well. What remains is a small polynomial system in a few core substrates, which is how multistationarity and the number of steady states of multisite phosphorylation, kinase cascades and two-component systems can be analyzed by hand.

## Sources

- Elisenda Feliu and Carsten Wiuf, "Variable elimination in post-translational modification reaction networks with mass-action kinetics", Journal of Mathematical Biology 66 (2012), 281–310, <https://doi.org/10.1007/s00285-012-0510-4>; numbering as in arXiv:1107.3531: Proposition 3.1, Proposition 3.17, Theorem 3.20 and Corollary 3.21.
