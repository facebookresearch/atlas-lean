# Symmetries of a selection process preserve transition probabilities

**Setting ([selection process](../selection-process.md)).** Let $G$ be a finite set of $n$ genetic sites, each holding allele $0$ or $1$; a state is $\mathbf x = (x_g)_{g \in G} \in \{0,1\}^G$. In each state $\mathbf x$, a parentage map $\alpha : G \to G$ and a mutation set $U \subseteq G$ are drawn with joint probability $p_{\mathbf x}(\alpha, U)$, and the next state is

$$x'_g = x_{\alpha(g)} \ \ (g \notin U), \qquad x'_g = 1 - x_{\alpha(g)} \ \ (g \in U).$$

The pair $(G, p)$ is a *selection process* if it satisfies the fixation axiom: some site $g$ and parentage maps $\alpha_1, \dots, \alpha_m$ with $p_{\mathbf x}(\alpha_k) > 0$ for all $k$ and all $\mathbf x$ satisfy $\alpha_1 \circ \cdots \circ \alpha_m(h) = g$ for every $h \in G$. Write $P_{\mathbf x \to \mathbf y}$ for the [transition probabilities](../transition.md) of the resulting selection Markov chain on $\{0,1\}^G$, and $(\mathbf x_\tau)_g = x_{\tau(g)}$ for a map $\tau : G \to G$.

**Definition.** A [*symmetry*](../is-symmetry.md) of $(G,p)$ is a permutation $\sigma$ of $G$ such that for every state $\mathbf x$, parentage map $\alpha$ and mutation set $U$,

$$p_{\mathbf x}(\alpha, U) = p_{\mathbf x_\sigma}\big(\sigma^{-1} \circ \alpha \circ \sigma,\ \sigma^{-1}(U)\big).$$

**Theorem.** For every symmetry $\sigma$ of $(G,p)$ and all states $\mathbf x, \mathbf y$,

$$P_{\mathbf x \to \mathbf y} = P_{\mathbf x_\sigma \to \mathbf y_\sigma}.$$

## Related topics

- [The symmetry group of a selection process](../symmetry-group.md): the symmetries form a subgroup $\mathrm{Sym}(G,p)$ of the permutations of $G$.
- [The classes of equivalent sites are the orbits of the symmetry group](../equivalent-iff-mem-orbit.md): sites $g$ and $h$ are equivalent exactly when $h$ lies in the orbit of $g$ under $\mathrm{Sym}(G,p)$.
- [A transitive symmetry group makes all sites equivalent](../equivalent-of-is-pretransitive.md): if $\mathrm{Sym}(G,p)$ acts transitively on $G$, any two sites are equivalent.
- [Symmetry of the all-one occupation limit](../all-one-occupancy-lim-comp-perm.md): states related by a symmetry have equal all-one occupation limits.
- [Single mutants at equivalent sites](../all-one-occupancy-lim-single-eq-of-equiv.md): a single mutant at either of two equivalent sites gives the same all-one occupation limit.

## Sources

- Benjamin Allen, "Symmetry in models of natural selection", *Journal of The Royal Society Interface* 20 (2023), 20230306, <https://doi.org/10.1098/rsif.2023.0306>. Numbering as in the preprint arXiv:2307.06495v1, <https://arxiv.org/abs/2307.06495v1>: Sections 2–4, the definition of symmetry, Theorem 1 (Section 3.4, p. 9) and Lemma 1.
