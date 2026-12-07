# No polynomial kernel for $k$-flow decomposition

Can preprocessing always shrink an instance of $k$-flow decomposition to an equivalent instance whose size is polynomial in the number $k$ of paths? This page asks whether the problem, parameterized by $k$, has a polynomial kernel.

**Problem.** Let $G$ be a directed acyclic graph with source $s$ and sink $t$, and let $f$ be an integral $s$–$t$ flow on it. A **flow decomposition** is a family of $s$–$t$ paths $p_1,\dots,p_k$ with positive integer weights $w_1,\dots,w_k$ such that every arc $e$ carries $f(e)=\sum_{i:\,e\in p_i}w_i$. **$k$-Flow Decomposition** ($k$-FD) asks whether a decomposition into at most $k$ paths exists, with parameter $k$. A **polynomial kernel** is an algorithm that transforms, in polynomial time, an instance $(I,k)$ into an equivalent instance $(I',k')$ with $|I'|,k'\le k^{O(1)}$. Here $\mathrm{coNP}/\mathrm{poly}$ is the class of problems that are in coNP when the algorithm also gets advice of polynomial size.

**Theorem.** $k$-FD admits no polynomial kernel unless $\mathrm{NP}\subseteq\mathrm{coNP}/\mathrm{poly}$.

## Expansion

The kernel lower bound comes from an AND-cross-composition of an NP-hard problem.

## Sources

- Kyle Kloster, Philipp Kuinke, Michael P. O'Brien, Felix Reidl, Fernando Sánchez Villaamil, Blair D. Sullivan and Andrew van der Poel, "A practical fpt algorithm for Flow Decomposition and transcript assembly", arXiv:1706.07851 (2017), Theorem thm:kfd_nopolyker (Section "Kernelization lower bounds"), <https://doi.org/10.48550/arXiv.1706.07851>.
