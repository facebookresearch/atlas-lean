# Generalized score of a partition of a tree profile

**Setting.** Let $X$ be a finite taxon set of size $n$ with a reference taxon $a\in X$. A profile $\pi$ is a finite indexed family of $m$ [unrooted binary phylogenetic trees](../../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md) on $X$, possibly empty. Repeated trees count once per index. Read each internal-edge split from the side not containing $a$. A bipartition $P_i$ has [support](../../../../not-yet-classified/multiple-consensus-trees/split-support.md) $m_i$, the number of trees of the profile containing it, and is a **majority** bipartition if $m_i > m/2$. The majority-rule consensus tree $C$ of $\pi$ consists of [all majority bipartitions](../../../../not-yet-classified/multiple-consensus-trees/majority-internal-splits.md), and its [weight](../../../../not-yet-classified/multiple-consensus-trees/consensus-weight.md) is

$$W_\pi(C) = \sum_{P_i \in C} m_i.$$

**Definition.** For a partition $\mathcal P_\pi = \{\pi_1,\dots,\pi_k\}$ of the profile indices into nonempty classes of sizes $p_1,\dots,p_k$ with majority consensus trees $C_1,\dots,C_k$, the **generalized score** is

$$W^k(\mathcal P_\pi) = \sum_{i=1}^k p_i\,W_{\pi_i}(C_i).$$

For the empty profile the score is the empty sum, $0$.

## Related topics

- [Tree profiles: the single-class and atomic scores](../../../../not-yet-classified/multiple-consensus-trees/generalized-score-values.md): for a nonempty profile the score of the partition into one class is the number of trees times the weight of the majority consensus tree of the whole profile, and that of the partition into singletons is the total number of internal splits, $m(n - 3)$ for $n \ge 3$ taxa.
- [Tree profiles: a single consensus of two trees](../../../../not-yet-classified/multiple-consensus-trees/generalized-score-pair.md): for two trees with $n_1$ and $n_2$ internal splits of which they share $k$, the partition into one class scores $4k$ and the partition into singletons $n_1 + n_2$, so the single class scores higher exactly when $4k > n_1 + n_2$; for $n\ge3$ taxa, this is $2k>n-3$.

## Sources

- A. Guénoche, "Multiple consensus trees: a method to separate divergent genes", BMC Bioinformatics 14 (2013) 46, Background, Definition 1, Examples 1–2, Proposition 1 and Methods, <https://doi.org/10.1186/1471-2105-14-46>, PMCID PMC3599424. The source's trees need not be resolved; here they are binary. The linked two-tree formula uses Definition 1; it is not the formula printed in Proposition 1.
