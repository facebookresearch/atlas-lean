# NP-completeness of $k$-flow weight assignment

If the source–sink paths of a flow decomposition are already known, can their weights be found efficiently? This page considers the complexity of recovering integral path weights for a prescribed set of paths in a flow on a directed acyclic graph.

**Problem.** Let $G$ be a directed acyclic graph with source $s$ and sink $t$, and let $f$ be an integral $s$–$t$ flow on it. A **flow decomposition** is a family of $s$–$t$ paths $p_1,\dots,p_k$ with positive integer weights $w_1,\dots,w_k$ such that every arc $e$ carries $f(e)=\sum_{i:\,e\in p_i}w_i$. **$k$-Flow Weight Assignment** has as input $G$, $f$ and a prescribed set of $s$–$t$ paths $p_1,\dots,p_k$. It asks for integral weights $w_1,\dots,w_k$ such that these paths with these weights form a flow decomposition of $(G,f)$. **Exact 3-Hitting Set** has as input a finite universe $\{u_1,\dots,u_n\}$ and a collection $\mathcal{S}$ of 3-element subsets of it. It asks for a subset $X$ of the universe such that every member of $\mathcal{S}$ intersects $X$ in exactly one element.

**Theorem.** Even with the $k$ paths prescribed, assigning integral weights to them so as to obtain a flow decomposition ($k$-Flow Weight Assignment) is NP-complete, by reduction from Exact 3-Hitting Set.

## Sources

- Kyle Kloster, Philipp Kuinke, Michael P. O'Brien, Felix Reidl, Fernando Sánchez Villaamil, Blair D. Sullivan and Andrew van der Poel, "A practical fpt algorithm for Flow Decomposition and transcript assembly", arXiv:1706.07851 (2017), Theorem thm:x3h-reduction (Section "Hardness of assigning weights"), <https://doi.org/10.48550/arXiv.1706.07851>.
