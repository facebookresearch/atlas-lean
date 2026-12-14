# Regrouping the coalescent-history sum by compact histories

Let $T_s$ be a rooted binary [species tree](../species-tree.md) in which each species labels at most one leaf, with branches $b = 1, \dots, m$ (named by their clusters, the sets of species below them) with [branch lengths](../branch-length.md) $\lambda_b$ in coalescent units. Lengths on the non-root branches may be any real numbers, including a separately supplied length for each leaf branch. The stored length of the root branch is not used. Let $T_g$ be a rooted binary gene tree topology on $n$ sampled lineages, with each leaf labelled by a sampled lineage and assigned a species. Several leaves may be assigned to the same species, so coalescences may occur on leaf branches. If a sampled species is absent from $T_s$, there are no histories. A [**coalescent history**](../histories.md) $h$ assigns each internal node of $T_g$ to a species-tree branch compatibly with ancestry; it determines the lower and upper lineage counts $u_b(h) \ge v_b(h)$ of every branch and the set $C_b(h)$ of $c_b(h) = u_b(h) - v_b(h)$ coalescences on $b$. The **coalescent-history sum** is

$$\sum_{h}\prod_{b=1}^{m}\frac{w_b(h)}{d_b(h)}\,p^{(b)}_{u_b(h)v_b(h)},\qquad d_b=\prod_{i=v_b+1}^{u_b}\binom i2,\qquad w_b(h)=c_b(h)!\prod_{x\in C_b(h)}\frac1{n_x(h,b)},$$

where the [branch factor](../branch-prob.md) $p^{(b)}_{uv}$ is $1$ if $b$ is the root branch or $u=0$, and [Tavaré's closed-form expression](../../ancestral-lineage-counting-and-tavar-s-formula/tavare-prob.md) at $\lambda_b$ otherwise. With arbitrary real lengths the factor need not be a probability. The denominator $d_b$ counts all orders of pairwise mergers from $u_b$ to $v_b$ lineages, and $n_x(h,b)$ is the number of coalescences on $b$ in the subtree of $T_g$ below and including $x$ (so $w_b$ counts the merger orders consistent with $T_g$). Real division by zero is read as zero. Empty products are $1$ and empty sums are $0$. The sum runs over all histories of $T_g$ in $T_s$, and the products over $b$ run over all branches. A [**compact coalescent history**](../compact-histories.md) $ch$ records only the upper lineage counts $v_b$ of the non-root branches. The set of [compact](../compact.md) histories consists exactly of these records for the histories of $T_g$ in $T_s$.

**Theorem.**

1. A compact history determines all lower and upper lineage counts and all numbers of coalescences: for every history $h$ and branch $b$, $u_b(h)$, $v_b(h)$ and $c_b(h)$ are the counts $u_b(ch)$, $v_b(ch)$ and $c_b(ch) = u_b(ch) - v_b(ch)$ of its compact history $ch$, where leaf branches have $u_b$ equal to their sample size, $u_b$ at an internal branch is the sum of the [upper counts](../upper-count.md) of its two immediate daughter branches, and $v_{\mathrm{root}} = 1$. The subtraction is on natural numbers.
2. For each compact history $ch$, let $H(ch)$ be the set of histories mapping to it and $d_b(ch)=\prod_{i=v_b(ch)+1}^{u_b(ch)}\binom i2$. The coalescent-history sum equals

    $$\sum_{ch}\prod_{b=1}^{m}\frac{p^{(b)}_{u_b(ch)v_b(ch)}}{d_b(ch)}\;C(ch),\qquad C(ch)=\prod_{b=1}^m c_b(ch)!\sum_{h\in H(ch)}\prod_{b}\prod_{x\in C_b(h)}\frac1{n_x(h,b)}.$$

3. For each compact history $ch$, the [coalescent coefficient](../coalescent-coeff.md) $C(ch)$ is computed by Wu's recurrence over the nodes of $T_g$: $C(ch) = \prod_b c_b(ch)! \sum_b C_2(T_g, b, c(ch))$, with $C_2$ the [restricted coefficient](../restricted-coeff.md) of his eqs. (8)–(9), evaluated at the vector $c(ch)$ of branch counts, extended by zero off the branch clusters.
4. There are at most $n^{m-1}$ compact histories, counting leaves of $T_g$ with multiplicity in $n$. Here $m$ includes the root branch.

The theorem is a regrouping of the expression on the right of Wu’s equation (1). It neither identifies that expression with the gene tree probability nor bounds the running time of an algorithm.

## Sources

- Y. Wu, "An algorithm for computing the gene tree probability under the multispecies coalescent and its application in the inference of population tree", Bioinformatics 32(12) (2016) i225–i233, <https://doi.org/10.1093/bioinformatics/btw261>, PMCID PMC4908345. Eqs. (1)–(9), Lemma 3.1, Theorem 3.2 and Section 3.4.
