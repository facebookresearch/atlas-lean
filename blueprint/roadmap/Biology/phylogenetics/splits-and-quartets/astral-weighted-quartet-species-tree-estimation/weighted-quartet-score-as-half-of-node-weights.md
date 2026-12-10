# Weighted quartet score as half of node weights

This page relates the weighted quartet score of a candidate species tree to weights given to its single internal nodes. The score measures how well the tree agrees with a family of gene trees, counted over the four-taxon sets of the leaves and over the loci.

Every internal node of an unrooted binary tree on a leaf set $L$ splits $L$ into three nonempty parts, a **tripartition** $A_1 \mid A_2 \mid A_3$; conversely the tripartitions determine the internal nodes, so internal nodes and tripartitions are used interchangeably. For distinct leaves $a, b, c, d$, $ab|cd$ denotes the unrooted quartet tree on $\{a, b, c, d\}$ that separates $\{a, b\}$ from $\{c, d\}$. A tripartition **induces $ab|cd$ at the pair $\{a, b\}$** if $a$ and $b$ lie in one part and $c$ and $d$ lie in the other two parts, one in each. An unrooted binary tree inducing $ab|cd$ does so at exactly two of its internal nodes: one inducing it at $\{a, b\}$ and one inducing it at $\{c, d\}$. For tripartitions $T$ and $T'$ of $L$, $QI(T, T')$ is the number of quartet trees that $T$ and $T'$ both induce at the same pair, as given in [Quartets shared by two tripartitions](quartets-shared-by-two-tripartitions.md).

For a family $\mathcal G = (g_1, \dots, g_k)$ of binary gene trees on $L$, indexed by locus so that two loci with the same topology count twice, the **tripartition weight** (Eq. 2) of a tripartition $T$ of $L$ is

$$w(T) = \sum_{i=1}^{k} \sum_{T' \in N(g_i)} QI(T, T'),$$

where $N(g_i)$ is the set of internal nodes of $g_i$. The **weighted quartet score** $\mathrm{WQ}(S)$ of a candidate unrooted binary species tree $S$ on $L$ is the number of pairs $(i, q)$ of a locus $i$ and a four-taxon set $q$ on which $g_i$ and $S$ induce the same quartet tree; equivalently it is $k$ times the [total quartet support](../quartet-support-and-determination-of-trees-by-qu/quartet-score.md) of $S$ with $f(q, \rho)$ the fraction of the loci whose gene tree induces the resolution $\rho$ of $q$, a resolution being one of the three unrooted quartet trees on $q$.

**Theorem.** Let $S$ be a candidate unrooted binary species tree on $L$, let $N(S)$ be the set of its internal nodes, and let $\mathrm{WQ}(S)$ be its weighted quartet score. It equals one half of the sum of $w$ over the internal nodes of $S$,

$$\mathrm{WQ}(S) = \frac{1}{2} \sum_{u \in N(S)} w(u):$$

a quartet tree $ab|cd$ induced by both $S$ and $g_i$ is induced at the same pair by exactly two pairs $(u, v)$ of an internal node $u$ of $S$ and an internal node $v$ of $g_i$ (the pair $\{a, b\}$ at both nodes, or the pair $\{c, d\}$ at both), and a pair of nodes inducing it at different pairs contributes nothing.

## Depends on

- [Total quartet support of a tree](../quartet-support-and-determination-of-trees-by-qu/quartet-score.md)
- [Quartets shared by two tripartitions](quartets-shared-by-two-tripartitions.md)

## Proof depends on

- [Quartets shared by two tripartitions](quartets-shared-by-two-tripartitions.md)

## Expansion

For a tripartition $T = A_1 \mid A_2 \mid A_3$ and a node $T' = B_1 \mid B_2 \mid B_3$ of a gene tree, the matrix $C$ has entries $C_{ij} = |A_i \cap B_j|$, the number of leaves in both $A_i$ and $B_j$. ASTRAL-II accumulates the matrix $C$ in a post-order traversal of each gene tree, so $w(T)$ costs $O(nk)$ time for $n$ taxa and $k$ genes (Algorithm 1).

## Sources

- S. Mirarab, T. Warnow, *ASTRAL-II: coalescent-based species tree estimation with many hundreds of taxa and thousands of genes*, Bioinformatics (2015). <https://doi.org/10.1093/bioinformatics/btv234> (PMCID: PMC4765870), Section 2 (Background: ASTRAL-I), Equation (2) and the sentence following it.
