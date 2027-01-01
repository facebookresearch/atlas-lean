# Standard loss count of an incomplete gene tree under taxon sampling

When a gene tree misses some species only because they were not sampled, the standard loss count computed on the restricted species tree is exactly the fewest losses over all ways of completing the gene tree, and the LCA mapping remains optimal.

**Setting.** Let $ST$ be a [rooted binary](../lcareconciliation/rooted-bin-tree.md) species tree and $gt$ a rooted binary gene tree whose leaves are labelled by leaves of $ST$, possibly with repeats. Its [leaf-species set](leaf-species.md) is $L(gt) \subseteq L(ST)$, and $gt$ is [complete](is-complete-gene-tree.md) if $L(gt) = L(ST)$. Let $\mathcal M$ be the [LCA mapping](../lcareconciliation/is-lcareconciliation.md) of $gt$ into $ST$. It sends each gene leaf to its species and each internal gene vertex to the least common ancestor of the images of its children. For a [reconciliation](../lcareconciliation/is-reconciliation.md) $f$, write $D(f)$ for its [number of duplications](../lcareconciliation/gd.md) and $L(f)$ for its [number of gene losses](../lcareconciliation/gl.md).

Let $ST(gt)$ be the [restriction](is-taxon-restriction.md) of $ST$ to $L(gt)$, with degree-2 nodes suppressed. Let $\mathcal M_R$ be the LCA mapping of $gt$ into $ST(gt)$, whose images are those of $\mathcal M$. The *standard loss count* is $L_{std}(gt, ST) = L(\mathcal M_R)$, the loss cost of $\mathcal M_R$ over $ST(gt)$.

A [completion](is-completion.md) of $gt$ is a complete binary gene tree $t$ obtained by inserting every missing species, at least once and possibly several times. The insertion embeds $gt$ into $t$, preserving and reflecting ancestry and leaf labels, and labels every new leaf by a species missing from $gt$. A number $v$ is the [sampling loss count](is-samp-loss-count.md) $L_{samp}(gt, ST)$ if two conditions hold:
- the LCA mapping of some completion has loss cost $v$ over $ST$;
- $v$ is at most the loss cost of every reconciliation of every completion.

**Theorem** (Bayzid and Warnow's Theorem 1, with the optimal completion its proof constructs).
1. $\mathcal M$ has the fewest duplications among the reconciliations of $gt$ into $ST$.
2. $\mathcal M_R$ has the fewest losses, and the smallest sum of duplications and losses, among the reconciliations of $gt$ into $ST(gt)$.
3. For every completion $t$ and every reconciliation $f$ of $t$ into $ST$, in particular the LCA mapping of $t$, $D(\mathcal M) \le D(f)$ and $D(\mathcal M) + L_{std}(gt, ST) \le D(f) + L(f)$.
4. The standard loss count is the sampling loss count: $L_{std}(gt, ST) = L_{samp}(gt, ST)$.
5. Some completion $t^*$ with LCA mapping $\mathcal M^*$ attains both minima at once, with $D(\mathcal M^*) = D(\mathcal M)$ and $L(\mathcal M^*) = L_{std}(gt, ST)$. Its duplication count and its loss count are each at most those of every reconciliation of every completion.

## Remarks

The source's claims beyond the statement above.

- Bayzid and Warnow, Eq. (1) (section "The standard formula for computing losses"), give the formula that defines the standard loss count.
- Their Theorem 1 states the optimality of the LCA mapping and the equality of the standard and the sampling loss counts.
- [Optimality of the LCA reconciliation](../lcareconciliation/lca-optimal.md)

## Sources

- M. S. Bayzid, T. Warnow, "Gene tree parsimony for incomplete gene trees: addressing true biological loss", Algorithms for Molecular Biology 13:1 (2018), Theorem 1 and Eq. (1), <https://doi.org/10.1186/s13015-017-0120-1>, PMCID PMC5774205.
