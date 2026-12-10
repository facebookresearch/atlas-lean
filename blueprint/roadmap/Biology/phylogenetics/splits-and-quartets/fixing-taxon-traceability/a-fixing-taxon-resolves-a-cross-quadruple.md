# A fixing taxon resolves a cross quadruple

This page concerns a cross quadruple, which is a set of four taxa that no single taxon set contains. It asks what a fixing taxon tells us about how supertrees of compatible input trees resolve that quadruple. A fixing taxon is a fifth taxon that occurs together with every three of the four.

**Setting.** Let $X$ be a set of $n$ taxa and $\mathcal S = \{Y_1,\dots,Y_k\}$ a collection of subsets of $X$ (the taxon sets of the available loci). A binary phylogenetic $X$-tree is an unrooted tree whose leaves are labelled one-to-one by the taxa of $X$ and whose inner vertices all have degree 3. For $Y \subseteq X$, $T|_Y$ is the tree obtained from $T$ by deleting the taxa of $X \setminus Y$ and suppressing the resulting vertices of degree 2. Trees $T_1,\dots,T_k$ on $Y_1,\dots,Y_k$ are **compatible** if some binary phylogenetic $X$-tree $T$, called a **supertree**, displays them, i.e. $T|_{Y_j} = T_j$ for all $j$. The resolution of $\{a,b,c,d\}$ in $T$ is $T|_{\{a,b,c,d\}}$. For a positive integer $c$, a $c$-subset $C \subseteq X$ is a **cross $c$-tuple** if $C \not\subseteq Y_j$ for all $j$; cross 4-tuples are **cross quadruples**. A taxon $x \notin C$ is a **fixing taxon** of the cross $c$-tuple $C = \{x_1,\dots,x_c\}$ if each of the $c$ sets $(C\setminus\{x_i\})\cup\{x\}$ is contained in some $Y_j$.

**Proposition.** If $n \ge 5$ and $x$ is a fixing taxon of the cross quadruple $\{a,b,c,d\}$, then any assignment of compatible trees $T_1,\dots,T_k$ on $Y_1,\dots,Y_k$ forces the same resolution of $\{a,b,c,d\}$ in every supertree.

## Expansion

If $x$ fixes $\{a,b,c,d\}$, the four quadruples obtained by swapping $x$ for one of $a,b,c,d$ are each displayed by some input tree, so their resolutions are fixed in any supertree. A case check on five taxa shows that the four quartets on $\{a,b,c,d,x\}$ containing $x$ determine the quartet on $\{a,b,c,d\}$.

## Sources

- Mareike Fischer, Janne Pott, "Perfect taxon sampling and fixing taxon traceability: Introducing a class of phylogenetically decisive collections of taxon sets", arXiv (2012). Proposition 3.4. <https://doi.org/10.48550/arXiv.1206.3472>. Published version: Bulletin of Mathematical Biology 87(7) (2025), article 94, <https://doi.org/10.1007/s11538-025-01457-7>; the locator refers to the arXiv version.
