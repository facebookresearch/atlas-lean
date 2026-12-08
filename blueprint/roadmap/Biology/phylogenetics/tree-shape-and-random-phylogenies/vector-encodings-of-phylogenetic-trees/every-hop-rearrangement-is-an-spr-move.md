# Every HOP rearrangement is an SPR move

This page compares the HOP rearrangement, which moves one entry of the vector encoding of a rooted binary phylogenetic tree, with the classical subtree prune-and-regraft operation on the tree itself.

**Trees.** A rooted binary phylogenetic tree on $X = \{1,\dots,n\}$ is a rooted tree with $n$ leaves bijectively labelled by $X$, every non-leaf, non-root node of out-degree $2$, and (for convenience) an extra root node of out-degree $1$ above the top split. A subtree prune-and-regraft (SPR) move removes a subtree from such a tree and regrafts it on a branch of the remaining tree.

**Tree representations.** A vector $\mathbf v$ over the alphabet $X$ is a *tree representation* if
1. every $i \in X$ occurs exactly twice in $\mathbf v$ (so $\mathbf v$ has length $2n$);
2. $v_1 = 1$;
3. for every $i \in X\setminus\{1\}$, the first occurrence of $i$ precedes the second occurrence of $i-1$;
4. for every $i \in X\setminus\{1\}$, the second occurrence of $i$ follows the second occurrence of $i-1$.

For the taxon ordering given by the labels $1,\dots,n$, each tree representation encodes exactly one rooted binary phylogenetic tree on $X$, and each such tree has exactly one tree representation.

**HOP rearrangement.** Writing $i$ and $\underline i$ for the first and second occurrence of $i$, a HOP on $i > 1$ moves the first occurrence $i$ to a new position between $v_1 = 1$ and $\underline{i-1}$.

**Theorem.** Through the correspondence between tree representations and trees, every HOP is a subtree prune-and-regraft (SPR) move.

## Proof sketch

A HOP changes only where one taxon's first occurrence sits, i.e. where its subtree is regrafted, which is why it is an SPR move.

## Sources

- Cedric Chauve, Caroline Colijn and Louxin Zhang, "A vector representation for phylogenetic trees", *Philosophical Transactions of the Royal Society B: Biological Sciences* 380 (2025), 20240226, <https://doi.org/10.1098/rstb.2024.0226>. Preprint version: arXiv:2405.07110 (2024), Proposition 1, item 1 (Section 3.2), <https://doi.org/10.48550/arXiv.2405.07110>.
