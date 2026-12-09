# Fixing taxon traceable collections are decisive

This page relates two properties of a collection of taxon sets. Phylogenetic decisiveness is hard to decide. Fixing taxon traceability means that cross quadruples can be resolved one after another by fixing taxa.

**Setting.** Let $X$ be a set of $n$ taxa and $\mathcal S = \{Y_1,\dots,Y_k\}$ a collection of subsets of $X$ (the taxon sets of the available loci). A binary phylogenetic $X$-tree is an unrooted tree whose leaves are labelled one-to-one by the taxa of $X$ and whose inner vertices all have degree 3. For $Y \subseteq X$, $T|_Y$ is the tree obtained from $T$ by deleting the taxa of $X \setminus Y$ and suppressing the resulting vertices of degree 2. $\mathcal S$ is **phylogenetically decisive** if for every binary phylogenetic $X$-tree $T$, the restrictions $T|_{Y_1},\dots,T|_{Y_k}$ determine $T$ uniquely, i.e. $T$ is the only binary phylogenetic $X$-tree with these restrictions. For a positive integer $c$, a $c$-subset $C \subseteq X$ is a **cross $c$-tuple** if $C \not\subseteq Y_j$ for all $j$; cross 4-tuples are **cross quadruples**.

A taxon $x \notin C$ is a **fixing taxon** of the cross $c$-tuple $C = \{x_1,\dots,x_c\}$ if each of the $c$ sets $(C\setminus\{x_i\})\cup\{x\}$ is contained in some $Y_j$. A cross $c$-tuple $C = \{x_1,\dots,x_c\}$ is **fixing-taxon resolvable** if there is $x \notin C$ such that each set $C_i = (C\setminus\{x_i\})\cup\{x\}$ meets one of three conditions. Either $C_i$ is not a cross tuple, or it has a fixing taxon, or it is reached at the end of a chain of cross tuples $C'_1,\dots,C'_l = C_i$ in which $C'_1$ has a fixing taxon and each later tuple has a fixing taxon once the earlier ones are counted as resolved. $\mathcal S$ is **fixing taxon ($c$-)traceable** if, resolving tuples in this way, every cross $c$-tuple is eventually resolved.

**Theorem.** Every fixing-taxon-traceable collection $\mathcal S$ (with $c = 4$) is phylogenetically decisive.

## Expansion

Resolved quadruples can then be used as if they were covered, which justifies the chains in the traceability definition. Induction over the resolution order shows that all quadruples are determined, and quartet-determined trees are unique, which proves decisiveness.

## Sources

- Mareike Fischer, Janne Pott, "Perfect taxon sampling and fixing taxon traceability: Introducing a class of phylogenetically decisive collections of taxon sets", arXiv (2012). Theorem 3.9. <https://doi.org/10.48550/arXiv.1206.3472>. Published version: Bulletin of Mathematical Biology 87(7) (2025), article 94, <https://doi.org/10.1007/s11538-025-01457-7>; the locator refers to the arXiv version.
