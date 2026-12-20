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

- Lemma 2.1: "The fair proportion index is a complete, linear phylogenetic diversity index on $\mathcal C$ for any cluster system $\mathcal C$ on $X$."
- Lemma 4.1: "Let $\mathcal C$ be a cluster system on $X$. Then $\mathbb{PD}(\mathcal C)$ is a linear subspace of $\mathbb R^{\mathcal P(X)}$ that has dimension $|\mathcal C|$."
- Theorem 4.3: "Let $\mathcal C$ be a cluster system on $X$. The Shapley value is the unique phylogenetic diversity index on $\mathbb{PD}(\mathcal C)$ that is additive and satisfies Pareto efficiency and group proportionality."
- Theorem 5.1: "Let $\mathcal S$ be a split system on $X$, $\Phi$ be the fair proportion index on $\mathbb L(\mathcal C(\mathcal S))$ and $\Psi'$ be the Shapley value on $\mathbb{PD}(\mathcal S)$. If $\tau$ is as defined in (15), then (16) $\Phi(\tau(\lambda)) = \Psi'(PD_\lambda)$ for all $\lambda \in \mathbb L(\mathcal S)$."
- Corollary 6.2: "Let $\mathcal S$ be a split system on $X$ and $\Phi$ be the fair proportion index on $\mathbb L(\mathcal C(\mathcal S))$. If $\tau$ is as defined in (17), then $\Psi_\tau(\Phi)$ is a complete linear phylogenetic diversity index on $\mathbb L(\mathcal S)$ and we have (18) $((\Psi_\tau(\Phi))(\lambda))(x) = \sum_{A|B \in \mathcal S:\, x \in A} \frac{\lambda(S)}{2 \cdot |A|}$ for all $\lambda \in \mathbb L(\mathcal S)$ and all $x \in X$."
- The split-system notions: [split systems](is-split-system.md), their [induced cluster systems](split-clusters.md) and [phylogenetic diversity games](split-pdgame.md), the maps [$\tau_1$](split-equal-share.md) and [$\tau_2$](split-proportional-share.md), and the [transported index](transported-fair-proportion.md).

## Sources

- V. Moulton, A. Spillner and K. Wicke, "Phylogenetic Diversity Indices from an Affine and Projective Viewpoint", *Bulletin of Mathematical Biology* 86 (2024), 103, <https://doi.org/10.1007/s11538-024-01332-x>. Preprint version: arXiv:2403.15842 (2024), Lemma 2.1 (fair proportion is complete and linear), Lemma 4.1 (dimension of $\mathbb{PD}(\mathcal C)$), the definition of group proportionality before Theorem 4.3, Theorem 4.3 (characterization of the Shapley value), Corollary 4.4 (fair proportion equals Shapley value), Theorem 5.1 (fair proportion transported by $\tau_2$ is the split Shapley value, eqs. (14)–(16)), Corollary 6.2 (split-system formula for $\tau_1$, eqs. (17)–(18)), <https://doi.org/10.48550/arXiv.2403.15842>.
