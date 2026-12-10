# Monotonic unanimous methods refine strict

This page compares the output of any monotonic, unanimous consensus method with the strict consensus tree of the same profile.

**Definitions.** A consensus method $\phi$ maps a profile $\mathcal P=(T_1,\dots,T_k)$ of phylogenetic $X$-trees (all rooted or all unrooted, all on the same taxon set $X$) to a single $X$-tree. A cluster of a rooted tree is the set of leaves of one of its pendant subtrees. A split $A|B$ of an unrooted tree is the bipartition of $X$ into two non-empty parts that you get by deleting one of its edges. Write $T\preceq T'$ ($T'$ refines $T$) if every cluster (rooted case) or split (unrooted case) of $T$ is a cluster/split of $T'$.

- $\phi$ is **monotonic** if, for profiles $\mathcal P=(T_1,\dots,T_k)$ and $\mathcal P'=(T_1',\dots,T_k')$, $T_i\preceq T_i'$ for all $i$ implies $\phi(\mathcal P)\preceq\phi(\mathcal P')$.
- $\phi$ is **unanimous** if $\phi(T,\dots,T)=T$ for every tree $T$.
- The **strict consensus** tree $\mathtt{strict}(\mathcal P)$ has exactly the clusters (splits) present in all trees of $\mathcal P$.

**Theorem.** If $\phi$ is monotonic and unanimous, then $\mathtt{strict}(\mathcal P)\preceq\phi(\mathcal P)$ for every profile $\mathcal P$.

## Expansion

A refinement argument on the input trees gives this result.

## Sources

- Mareike Fischer, Michael Hendriksen, "A survey of the monotonicity and non-contradiction of consensus methods and supertree methods", arXiv:2102.04502 (2021), Theorem 3.9, <https://doi.org/10.48550/arXiv.2102.04502>.
