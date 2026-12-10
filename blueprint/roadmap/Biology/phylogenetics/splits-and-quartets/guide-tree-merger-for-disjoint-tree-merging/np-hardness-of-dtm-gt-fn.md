# NP-hardness of DTM-GT-FN

This page concerns the computational complexity of disjoint tree merging with a guide tree. The problem asks for a tree that combines leaf-disjoint phylogenetic trees, agrees with each of them and stays as close as possible to a guide tree on all the species. The merged trees may be blended together.

**Definitions.** Trees are unrooted and leaf-labelled by a taxon set $S$, and $L(t)$ denotes the leaf set of a tree $t$. For $S'\subseteq S$, $T|S'$ is the homeomorphic subtree induced on $S'$ (degree-two nodes suppressed). Each edge $e$ of a tree $t$ defines a bipartition $\pi_e$ of $L(t)$. Each tree $t$ is identified with its set $C(t)=\{\pi_e : e\in E(t)\}$ of edge bipartitions, and the false-negative distance is $FN(A,B)=|C(B)\setminus C(A)|$. A **compatibility supertree** for $\mathcal T=\{T_1,\dots,T_k\}$ is a tree $T$ with $L(T)=\bigcup_iL(T_i)$ and $T|L(T_i)=T_i$ for all $i$.

**DTM-GT-FN.** Given leaf-disjoint binary trees $\mathcal T=\{T_1,\dots,T_k\}$ (constraint trees) and a guide tree $T^*$ on $S=\bigcup_iL(T_i)$, find a compatibility supertree $T$ minimising $|C(T^*)\setminus C(T)|$.

**Theorem.** DTM-GT-FN is NP-hard.

## Sources

- Smirnov V, Warnow T, "Unblended disjoint tree merging using GTM improves species tree estimation" (2020), Theorem 1 (NP-hardness), <https://doi.org/10.1186/s12864-020-6605-1>, PMCID PMC7161100.
