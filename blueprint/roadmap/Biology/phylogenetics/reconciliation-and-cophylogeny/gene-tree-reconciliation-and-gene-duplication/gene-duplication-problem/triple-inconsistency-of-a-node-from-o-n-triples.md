# Triple-inconsistency of a node from O(n) triples

This page is about deciding whether a node of a gene tree is triple-inconsistent with a species tree. It answers which small set of rooted triples, linear in the number of taxa, is enough to check for that node.

**Setting.** All trees are rooted and full binary. $G$ is a gene tree and $S$ is a species tree on the same set of $n$ taxa, and each gene is identified with its taxon. For a node $v$ of $G$, $G(v)$ is the subtree below $v$ and $L(G(v))$ is its leaf set. A rooted triple $xy|z$ on three leaves is displayed by a tree $T$ if $\mathrm{LCA}_T(x,y)$ lies strictly below $\mathrm{LCA}_T(x,z)$. $\mathrm{Trip}_G(u)$ is the set of rooted triples displayed by $G$ whose three leaves have least common ancestor $u$. The node $u$ is **triple-inconsistent** with $S$ if some triple of $\mathrm{Trip}_G(u)$ is not displayed by $S$.

**Lemma.** Let $u$ be a node of $G$ with children $v, w$, and fix $a \in L(G(w))$ and $b \in L(G(v))$. Then $u$ is triple-inconsistent iff $S$ fails to display $xb|a$ for some $x \in L(G(v)) \setminus \{b\}$ or $za|b$ for some $z \in L(G(w)) \setminus \{a\}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- W.-C. Chang, G. J. Burleigh, D. F. Fernández-Baca, O. Eulenstein, "An ILP solution for the gene duplication problem", BMC Bioinformatics 12 (Suppl 1): S14 (2011), Methods, section "An ILP solution for the T-Inconsistency problem", paragraph "Variables D(g)", <https://doi.org/10.1186/1471-2105-12-s1-s14>, PMCID PMC3044268.
