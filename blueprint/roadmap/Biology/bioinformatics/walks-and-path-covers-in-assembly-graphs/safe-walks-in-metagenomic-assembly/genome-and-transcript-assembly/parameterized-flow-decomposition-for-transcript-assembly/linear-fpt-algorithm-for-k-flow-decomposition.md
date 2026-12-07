# Linear FPT algorithm for $k$-flow decomposition

How fast can one decide whether an integral flow on a directed acyclic graph splits into at most $k$ weighted source–sink paths? This is the step that turns a splice graph into candidate transcripts. This page measures the running time of that decision in the number $k$ of paths and in the input size.

**Problem.** Let $G$ be a directed acyclic graph with source $s$ and sink $t$, and let $f$ be an integral $s$–$t$ flow on it. In transcript assembly, nodes are exon segments, arcs are observed splice junctions and $f$ is read coverage. A **flow decomposition** is a family of $s$–$t$ paths $p_1,\dots,p_k$ with positive integer weights $w_1,\dots,w_k$ such that every arc $e$ carries $f(e)=\sum_{i:\,e\in p_i}w_i$. The paths are candidate transcripts and the weights are their abundances. **$k$-Flow Decomposition** ($k$-FD) asks whether a decomposition into at most $k$ paths exists, and it is NP-hard. Let $n=|V(G)|$ be the number of nodes of $G$, and let $\lambda$ be the logarithm of the largest flow value.

**Theorem.** $k$-FD is solvable in time $2^{O(k^2)}(n+\lambda)$, i.e. it is fixed-parameter tractable in the number $k$ of paths and linear in the input size; the explicit bound is $4^{k^2}k^{1.5k}k^{o(k)}1.765^k\,(n+\lambda)$.

## Expansion

The algorithm is a dynamic program over a topological ordering $v_1,\dots,v_n$. For each prefix $S_i=\{v_1,\dots,v_i\}$, it enumerates the routings of the $k$ unknown paths over the cut of arcs leaving $S_i$. There are at most $\sqrt{k}\,(0.649k)^k$ such routings, and each one extends a routing of the previous cut. The weights are not guessed. Each candidate routing yields a system of linear equations "flow on arc $e$ equals the sum of the weights of the paths through $e$". The equations collected along the scan are solved over the integers with Lenstra-type integer programming in dimension $k$, which is FPT in $k$ (time $O(k^{2.5k+o(k)}|L|)$, where $|L|$ is the encoding size of the system). Table entries whose linear system has no solution can be discarded.

## Sources

- Kyle Kloster, Philipp Kuinke, Michael P. O'Brien, Felix Reidl, Fernando Sánchez Villaamil, Blair D. Sullivan and Andrew van der Poel, "A practical fpt algorithm for Flow Decomposition and transcript assembly", arXiv:1706.07851 (2017), Theorem mainthm (Introduction) and Theorem thm:runtime (Section "A linear fpt algorithm for k-FD"), <https://doi.org/10.48550/arXiv.1706.07851>.
