# No polynomial kernel for weight-restricted $k$-FD

If the path weights in a flow decomposition may come only from a fixed set of integers, can preprocessing shrink an instance to a size polynomial in the number $k$ of paths? This page asks whether such weight-restricted variants of $k$-flow decomposition have polynomial kernels.

**Problem.** Let $G$ be a directed acyclic graph with source $s$ and sink $t$, and let $f$ be an integral $s$–$t$ flow on it. A **flow decomposition** is a family of $s$–$t$ paths $p_1,\dots,p_k$ with positive integer weights $w_1,\dots,w_k$ such that every arc $e$ carries $f(e)=\sum_{i:\,e\in p_i}w_i$. **$k$-Flow Decomposition** ($k$-FD) asks whether a decomposition into at most $k$ paths exists. Let $U\subset\mathbb{Z}$ be a set of allowed weights. In the source's construction, the weights come from $\{1,2,4\}$. **$U$-$k$-FD** asks, given $G$, $f$, an integer $k$ and $U$, whether $(G,f)$ has a flow decomposition into $k$ paths whose weights are all members of $U$. **$U$-$k$-FR** ($U$-$k$-Flow Routing) asks, given $G$, $f$ and $k$ integers $w_1,\dots,w_k$ taken from $U$, whether $(G,f)$ has a flow decomposition into $k$ paths with respective weights $w_1,\dots,w_k$. A **polynomial kernel** is an algorithm that transforms, in polynomial time, an instance $(I,k)$ into an equivalent instance $(I',k')$ with $|I'|,k'\le k^{O(1)}$. Here $\mathrm{coNP}/\mathrm{poly}$ is the class of problems that are in coNP when the algorithm also gets advice of polynomial size.

**Theorem.** The $k$-FD variants with weights restricted to the source's specific weight set $U$ built from $\{1,2,4\}$, namely $U$-$k$-FD and $U$-$k$-FR, admit no polynomial kernel unless $\mathrm{NP}\subseteq\mathrm{coNP}/\mathrm{poly}$.

## Sources

- Kyle Kloster, Philipp Kuinke, Michael P. O'Brien, Felix Reidl, Fernando Sánchez Villaamil, Blair D. Sullivan and Andrew van der Poel, "A practical fpt algorithm for Flow Decomposition and transcript assembly", arXiv:1706.07851 (2017), Corollary following Theorem thm:kfd_nopolyker (Section "Kernelization lower bounds"), <https://doi.org/10.48550/arXiv.1706.07851>.
