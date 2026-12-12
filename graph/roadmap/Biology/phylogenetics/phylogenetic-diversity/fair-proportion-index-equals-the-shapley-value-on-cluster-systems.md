# Fair proportion index equals the Shapley value on cluster systems

The fair proportion index, which shares the weight of every cluster equally among its members, is the Shapley value of the phylogenetic diversity game, for every cluster system and not only for rooted trees.

**Setting.** Let $X$ be a finite set of species and $\mathcal C$ a finite family of subsets of $X$, such as a *cluster system* (a family of nonempty subsets; for a rooted phylogenetic tree, the leaf sets below its edges). A *weighting* is a function $\omega$ from the subsets of $X$ to $\mathbb R$; only its values on $\mathcal C$ matter. The [fair proportion index](fair-proportion.md) is

$$(FP(\omega))(x)=\sum_{C\in\mathcal C:\ x\in C}\frac{\omega(C)}{|C|},\qquad x\in X .$$

The weighting $\omega$ induces the [phylogenetic diversity game](pd-game.md) $PD_\omega(M)=\sum_{C\in\mathcal C:\ M\cap C\neq\emptyset}\omega(C)$ for $M\subseteq X$. For $C \subseteq X$, the [game](../../../GameTheory/cooperative-games/dual-games-and-group-proportionality/intersection-game.md) $g_C$ gives $1$ to the coalitions that meet $C$ and $0$ to the others, so $g_\emptyset = 0$. The [Shapley value](../../../GameTheory/cooperative-games/shapley-value/shapley-formula.md) of a game $g$ with $g(\emptyset) = 0$ is

$$(SV(g))(x)=\frac1{|X|!}\sum_{M\ni x}(|M|-1)!\,(|X|-|M|)!\,\big(g(M)-g(M\setminus\{x\})\big).$$

**Theorem** (Moulton, Spillner and Wicke's Corollary 4.4, which they state for cluster systems). For every finite family $\mathcal C$ of subsets of $X$ and every weighting $\omega$,

$$FP(\omega)=SV\Big(\sum_{C\in\mathcal C}\omega(C)\,g_C\Big)=SV(PD_\omega).$$

## Remarks

The source's claims beyond the statement above.

- For a cluster system, whose clusters are nonempty, the fair proportion index is complete and linear (Lemma 2.1).
- The space of diversity games of a cluster system has one dimension per cluster (Lemma 4.1). On it, group proportionality together with additivity and efficiency characterizes the Shapley value (Theorem 4.3).
- For a split system, giving each side of a split a share of its weight proportional to the size of the opposite side turns the fair proportion index into the Shapley value (Theorem 5.1). Equal shares give a complete linear diversity index (Corollary 6.2).
- The split-system notions: [split systems](is-split-system.md), their [induced cluster systems](split-clusters.md) and [phylogenetic diversity games](split-pdgame.md), the maps [$\tau_1$](split-equal-share.md) and [$\tau_2$](split-proportional-share.md), and the [transported index](transported-fair-proportion.md).

## Sources

- V. Moulton, A. Spillner and K. Wicke, "Phylogenetic Diversity Indices from an Affine and Projective Viewpoint", *Bulletin of Mathematical Biology* 86 (2024), 103, <https://doi.org/10.1007/s11538-024-01332-x>. Preprint version: arXiv:2403.15842 (2024), Lemma 2.1 (fair proportion is complete and linear), Lemma 4.1 (dimension of $\mathbb{PD}(\mathcal C)$), the definition of group proportionality before Theorem 4.3, Theorem 4.3 (characterization of the Shapley value), Corollary 4.4 (fair proportion equals Shapley value), Theorem 5.1 (fair proportion transported by $\tau_2$ is the split Shapley value, eqs. (14)–(16)), Corollary 6.2 (split-system formula for $\tau_1$, eqs. (17)–(18)), <https://doi.org/10.48550/arXiv.2403.15842>.
