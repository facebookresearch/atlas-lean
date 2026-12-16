# Robinson–Foulds distance via the LCA mapping

**Robinson–Foulds distance via the LCA mapping** (Bansal, Burleigh, Eulenstein and Fernández-Baca 2010, Lemmas 1 and 2). Fix a finite set $L$ of leaves. A rooted phylogenetic tree with leaf set $L$ and no unary node (no node, the root included, has exactly one child) is encoded by its clusters, the sets of leaves below its nodes, which form a [hierarchy](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/is-hierarchy.md) on $L$; a fully binary rooted tree (every node has zero or two children) is encoded by a [binary hierarchy](../../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/is-binary-hierarchy.md) on $L$. For a family $H$ of subsets of $L$, let $I(H)$ be the set of its members $C$ with $|C| \ge 2$ and $C \ne L$; for the hierarchy of a tree, these are the clusters of its non-root internal nodes, one for each such node. For families $H_S$ and $H_T$ of sets of leaves, the (unnormalized) **Robinson–Foulds distance** $\mathrm{RF}(H_S, H_T)$ is the number of sets that lie in exactly one of $I(H_S)$ and $I(\{C \cap L : C \in H_T\})$. For $C \subseteq L$, let $\mathrm{lca}_{H}(C)$ be the set of the leaves of $L$ that lie in every member of $H$ containing $C$; for the cluster $C$ of a node $u$ of a tree $S$, $\mathrm{lca}_{H_T}(C)$ is the set of leaves below the image $\mathcal M_{S,T}(u)$ of $u$ under the LCA mapping from $S$ to $T$.

Let $S$ be a rooted phylogenetic tree with leaf set $L$ and no unary node and $T$ a fully binary rooted tree with leaf set $L$, given by a hierarchy $H_S$ and a binary hierarchy $H_T$ on $L$, and write $I(S) = I(H_S)$, $I(T) = I(H_T)$ and $\mathcal F_T = \{C \in I(S) : C \notin I(T)\}$. Then:

1. (Lemma 1.) $\mathrm{RF}(H_S, H_T) = |I(T)| - |I(S)| + 2\,|\mathcal F_T|$, an identity of integers;
2. (Lemma 2.) for every $C \in I(S)$, $C \in I(T)$ if and only if $|C| = |\mathrm{lca}_{H_T}(C)|$.

## Remarks

The source's claims beyond the statement above. Bansal et al. state Lemmas 1 and 2 for an input tree $S$ and a fully binary supertree $T$ on the same leaves, without explicitly ruling out unary nodes in $S$ (section "Structural Properties", Definition 6 and Lemmas 1 and 2). The cluster formulation above has no unary nodes. For a profile $\mathcal P=(T_1,\dots,T_k)$ with leaf sets $L_i$, the source takes a supertree $T^*$ to be fully binary on $\bigcup_i L_i$. It adds the distances from each $T_i$ to the subtree of $T^*$ induced by $L_i$, and seeks a supertree with the smallest sum (section "The RF Supertree Problem", Definition 1 and Problem 1). The paragraph and remark after Lemma 2 describe an $O(n)$ distance calculation using the LCA mapping for a common leaf set labelled $1,\dots,n$; this count-based argument uses the no-unary setting above.

## Sources

- M. S. Bansal, J. G. Burleigh, O. Eulenstein, D. Fernández-Baca, "Robinson-Foulds supertrees", Algorithms for Molecular Biology 5 (2010) 18, Definitions 1 and 6, Lemmas 1–2, <https://doi.org/10.1186/1748-7188-5-18>, PMCID PMC2846952.
