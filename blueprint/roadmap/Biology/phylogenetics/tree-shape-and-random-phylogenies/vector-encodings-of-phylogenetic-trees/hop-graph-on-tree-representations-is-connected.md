# HOP graph on tree representations is connected

This page asks whether single HOP rearrangements, applied to the vector encodings of rooted binary phylogenetic trees, can turn any tree representation into any other one on the same taxa.

**Trees.** A rooted binary phylogenetic tree on $X = \{1,\dots,n\}$ is a rooted tree with $n$ leaves bijectively labelled by $X$, every non-leaf, non-root node of out-degree $2$, and (for convenience) an extra root node of out-degree $1$ above the top split. A taxon ordering is the indexing of the taxa by $1,\dots,n$.

**Tree representations.** A vector $\mathbf v$ over the alphabet $X$ is a *tree representation* if
1. every $i \in X$ occurs exactly twice in $\mathbf v$ (so $\mathbf v$ has length $2n$);
2. $v_1 = 1$;
3. for every $i \in X\setminus\{1\}$, the first occurrence of $i$ precedes the second occurrence of $i-1$;
4. for every $i \in X\setminus\{1\}$, the second occurrence of $i$ follows the second occurrence of $i-1$.

**HOP rearrangement.** Writing $i$ and $\underline i$ for the first and second occurrence of $i$, a HOP on $i > 1$ moves the first occurrence $i$ to a new position between $v_1 = 1$ and $\underline{i-1}$.

**Theorem.** On $X$, for a fixed taxon ordering, the graph on tree representations whose edges are single HOPs is connected.

## Sources

- Cedric Chauve, Caroline Colijn and Louxin Zhang, "A vector representation for phylogenetic trees", *Philosophical Transactions of the Royal Society B: Biological Sciences* 380 (2025), 20240226, <https://doi.org/10.1098/rstb.2024.0226>. Preprint version: arXiv:2405.07110 (2024), Proposition 1, item 2 (Section 3.2), <https://doi.org/10.48550/arXiv.2405.07110>.
