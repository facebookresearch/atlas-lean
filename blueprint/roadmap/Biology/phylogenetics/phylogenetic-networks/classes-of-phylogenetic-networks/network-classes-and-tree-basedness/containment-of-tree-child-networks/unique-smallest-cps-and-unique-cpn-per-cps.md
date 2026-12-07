# Unique smallest CPS and unique CPN per CPS

This page is about the link between cherry-picking networks and the cherry-picking sequences that reduce or build them, once the taxa are totally ordered. It asks whether a network has one canonical sequence, and whether a sequence builds one network when the construction rules are fixed.

**Setting.** A (rooted) phylogenetic network on a finite taxon set $X$ is a directed acyclic multigraph with a root of out-degree $1$, leaves of in-degree $1$ bijectively labelled by $X$, tree nodes (in-degree $1$, out-degree $\ge 2$) and reticulations (in-degree $\ge 2$, out-degree $1$). An ordered pair of leaves $(x,y)$ with parents $p_x,p_y$ is a *cherry* if $p_x=p_y$ and a *reticulated cherry* if $p_x$ is a reticulation, $p_y$ is a tree node and $p_y$ is a parent of $p_x$. *Reducing* $(x,y)$ deletes $x$ (cherry) or the reticulation edge $p_y p_x$ (reticulated cherry), then suppresses degree-$2$ nodes; it does nothing if $(x,y)$ is neither. A sequence $S$ of ordered pairs *reduces* $N$ if applying its pairs in order leaves a single leaf below the root. A *cherry-picking sequence* (CPS) is a sequence of ordered pairs of distinct taxa in which the second coordinate of every pair occurs as a first coordinate later in the sequence, or is the second coordinate of the last pair. A *cherry-picking network* (CPN) is a network reduced by some CPS. A *minimal CPS* of $N$ is a CPS that reduces $N$ and has the smallest length among all sequences of ordered pairs that reduce $N$.

Reversing a CPS $S=(x_1,y_1),\dots,(x_{|S|},y_{|S|})$ rebuilds a network: starting from a network on the single leaf $y_{|S|}$, one adds back the pairs $S_{|S|},\dots,S_1$ in turn. This needs a fixed rule, for cherries and for reticulated cherries, for how a pair is re-attached, for example whether the new edge leaves an existing tree node or a new one. The paper lists such construction rules, and a *construction class* $(A,B)$ is the class of CPNs built with a fixed cherry rule $A$ and a fixed reticulated-cherry rule $B$. The paper considers eight such classes.

Given a total order on $X$, ordered pairs are compared lexicographically: $(a,b)<(c,d)$ if and only if $a<c$, or $a=c$ and $b<d$. For two CPSs $S$ and $S'$, a shorter one is smaller. If $|S|=|S'|$ and $i$ is the first index with $S_i\neq S'_i$, then $S<S'$ if and only if $S_i<S'_i$. The *lexicographically smallest minimal CPS* of a CPN $N$ is the smallest, in this order, among the CPSs that reduce $N$.

**Theorem.** Fix a total order on $X$. Every CPN on $X$ has a unique lexicographically smallest minimal CPS, every CPS builds a unique CPN within each of the paper's eight construction classes.

## Expansion

Choosing the smallest available pair at every step gives the smallest CPS, which is a canonical sequence for the network.

## Sources

- R. Janssen and Y. Murakami, *On cherry-picking and network containment*, arXiv:1812.08065 (2018). <https://doi.org/10.48550/arXiv.1812.08065> Theorem 2 (Section 3). Published version: Theoretical Computer Science 856 (2021) 121–150, <https://doi.org/10.1016/j.tcs.2020.12.031>.
