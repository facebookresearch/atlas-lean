# No cross quadruple implies decisiveness

This page gives a simple sufficient condition for phylogenetic decisiveness of a collection of taxon sets. The condition concerns the quadruples of taxa that no single taxon set contains.

**Setting.** Let $X$ be a set of $n$ taxa and $\mathcal S = \{Y_1,\dots,Y_k\}$ a collection of subsets of $X$ (the taxon sets of the available loci). A binary phylogenetic $X$-tree is an unrooted tree whose leaves are labelled one-to-one by the taxa of $X$ and whose inner vertices all have degree 3. For $Y \subseteq X$, $T|_Y$ is the tree obtained from $T$ by deleting the taxa of $X \setminus Y$ and suppressing the resulting vertices of degree 2. $\mathcal S$ is **phylogenetically decisive** if for every binary phylogenetic $X$-tree $T$, the restrictions $T|_{Y_1},\dots,T|_{Y_k}$ determine $T$ uniquely, i.e. $T$ is the only binary phylogenetic $X$-tree with these restrictions. For a positive integer $c$, a $c$-subset $C \subseteq X$ is a **cross $c$-tuple** if $C \not\subseteq Y_j$ for all $j$; cross 4-tuples are **cross quadruples**.

**Proposition.** If $\mathcal S$ has no cross quadruple, it is phylogenetically decisive.

## Sources

- Mareike Fischer, Janne Pott, "Perfect taxon sampling and fixing taxon traceability: Introducing a class of phylogenetically decisive collections of taxon sets", arXiv (2012). Proposition 3.1. <https://doi.org/10.48550/arXiv.1206.3472>. Published version: Bulletin of Mathematical Biology 87(7) (2025), article 94, <https://doi.org/10.1007/s11538-025-01457-7>; the locator refers to the arXiv version.
