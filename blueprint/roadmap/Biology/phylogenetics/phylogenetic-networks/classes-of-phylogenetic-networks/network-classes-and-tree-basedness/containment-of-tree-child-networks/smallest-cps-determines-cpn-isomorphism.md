# Smallest CPS determines CPN isomorphism

This page is about telling cherry-picking networks apart by their sequences. It asks, for networks in one reconstructible construction class and a fixed total order on the taxa, how the smallest cherry-picking sequence of a network relates to whether two networks are isomorphic.

**Setting.** A (rooted) phylogenetic network on a finite taxon set $X$ is a directed acyclic multigraph with a root of out-degree $1$, leaves of in-degree $1$ bijectively labelled by $X$, tree nodes (in-degree $1$, out-degree $\ge 2$) and reticulations (in-degree $\ge 2$, out-degree $1$). Two networks on $X$ are *isomorphic* if a graph isomorphism between them maps each leaf to the leaf with the same label. An ordered pair of leaves $(x,y)$ with parents $p_x,p_y$ is a *cherry* if $p_x=p_y$ and a *reticulated cherry* if $p_x$ is a reticulation, $p_y$ is a tree node and $p_y$ is a parent of $p_x$. *Reducing* $(x,y)$ deletes $x$ (cherry) or the reticulation edge $p_y p_x$ (reticulated cherry), then suppresses degree-$2$ nodes; it does nothing if $(x,y)$ is neither. A sequence $S$ of ordered pairs *reduces* $N$ if applying its pairs in order leaves a single leaf below the root. A *cherry-picking sequence* (CPS) is a sequence of ordered pairs of distinct taxa in which the second coordinate of every pair occurs as a first coordinate later in the sequence, or is the second coordinate of the last pair. A *cherry-picking network* (CPN) is a network reduced by some CPS. A *minimal CPS* of $N$ is a CPS that reduces $N$ and has the smallest length among all sequences of ordered pairs that reduce $N$.

Reversing a CPS rebuilds a network once one fixes, for cherries and for reticulated cherries, how a pair is re-attached. The paper lists such construction rules, and calls a class of CPNs built with a fixed rule pair *reconstructible* if two networks of the class with a common minimal CPS are isomorphic.

Given a total order on $X$, ordered pairs are compared lexicographically: $(a,b)<(c,d)$ if and only if $a<c$, or $a=c$ and $b<d$. For two CPSs $S$ and $S'$, a shorter one is smaller. If $|S|=|S'|$ and $i$ is the first index with $S_i\neq S'_i$, then $S<S'$ if and only if $S_i<S'_i$. The *smallest CPS* of a CPN $N$ is the smallest, in this order, among the CPSs that reduce $N$.

**Theorem.** Fix a total order on $X$. Then, within a reconstructible class two CPNs are isomorphic if and only if they have the same smallest CPS.

## Expansion

The smallest CPS, obtained by choosing the smallest available pair at every step, is a canonical sequence, which serves as an isomorphism certificate inside a reconstructible class.

## Sources

- R. Janssen and Y. Murakami, *On cherry-picking and network containment*, arXiv:1812.08065 (2018). <https://doi.org/10.48550/arXiv.1812.08065> Corollary 2 (Section 3). Published version: Theoretical Computer Science 856 (2021) 121–150, <https://doi.org/10.1016/j.tcs.2020.12.031>.
