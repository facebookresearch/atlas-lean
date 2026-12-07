# Strict and majority-rule consensus are monotonic

This page asks whether strict consensus and majority-rule consensus stay robust when formerly unresolved clades in the input trees get resolved. In other words, can refining the input trees only refine the consensus tree?

**Definitions.** A consensus method $\phi$ maps a profile $\mathcal P=(T_1,\dots,T_k)$ of phylogenetic $X$-trees (all rooted or all unrooted, all on the same taxon set $X$) to a single $X$-tree. A cluster of a rooted tree is the set of leaves of one of its pendant subtrees. A split $A|B$ of an unrooted tree is the bipartition of $X$ into two non-empty parts that you get by deleting one of its edges. Write $T\preceq T'$ ($T'$ refines $T$) if every cluster (rooted case) or split (unrooted case) of $T$ is a cluster/split of $T'$.

- $\phi$ is **monotonic** if, for profiles $\mathcal P=(T_1,\dots,T_k)$ and $\mathcal P'=(T_1',\dots,T_k')$, $T_i\preceq T_i'$ for all $i$ implies $\phi(\mathcal P)\preceq\phi(\mathcal P')$: resolving previously unresolved clades in the input can only refine the consensus, never contradict it.
- The **strict consensus** tree $\mathtt{strict}(\mathcal P)$ has exactly the clusters (splits) present in all trees of $\mathcal P$.
- For $p>50$, the **majority-rule consensus** tree $\mathtt{MR}_p(\mathcal P)$ has exactly the clusters (splits) present in at least $p\%$ of the trees of $\mathcal P$.

**Theorem.** Strict consensus and majority-rule consensus $\mathtt{MR}_p$ ($p>50$) are monotonic.

## Sources

- Mareike Fischer, Michael Hendriksen, "A survey of the monotonicity and non-contradiction of consensus methods and supertree methods", arXiv:2102.04502 (2021), Theorem 3.1 (from earlier work of McMorris and coauthors), <https://doi.org/10.48550/arXiv.2102.04502>.
