# HOP neighbourhoods have quadratic size

This page asks how many rooted binary phylogenetic trees on $n$ taxa can be reached from a given tree by one HOP rearrangement of its vector encoding, as a function of $n$.

**Trees.** A rooted binary phylogenetic tree on $X = \{1,\dots,n\}$ is a rooted tree with $n$ leaves bijectively labelled by $X$, every non-leaf, non-root node of out-degree $2$, and (for convenience) an extra root node of out-degree $1$ above the top split.

**Tree representations.** A vector $\mathbf v$ over the alphabet $X$ is a *tree representation* if
1. every $i \in X$ occurs exactly twice in $\mathbf v$ (so $\mathbf v$ has length $2n$);
2. $v_1 = 1$;
3. for every $i \in X\setminus\{1\}$, the first occurrence of $i$ precedes the second occurrence of $i-1$;
4. for every $i \in X\setminus\{1\}$, the second occurrence of $i$ follows the second occurrence of $i-1$.

For the taxon ordering given by the labels $1,\dots,n$, each tree representation encodes exactly one rooted binary phylogenetic tree on $X$, and each such tree has exactly one tree representation.

**HOP rearrangement.** Writing $i$ and $\underline i$ for the first and second occurrence of $i$, a HOP on $i > 1$ moves the first occurrence $i$ to a new position between $v_1 = 1$ and $\underline{i-1}$. The HOP neighbourhood of a tree is the set of trees that differ from it by exactly one HOP on its tree representation.

**Theorem.** For trees on $X$, the HOP neighbourhood of any tree has size quadratic in $n$.

## Sources

- Cedric Chauve, Caroline Colijn and Louxin Zhang, "A vector representation for phylogenetic trees", *Philosophical Transactions of the Royal Society B: Biological Sciences* 380 (2025), 20240226, <https://doi.org/10.1098/rstb.2024.0226>. Preprint version: arXiv:2405.07110 (2024), Proposition 1, item 3 (Section 3.2), <https://doi.org/10.48550/arXiv.2405.07110>.
