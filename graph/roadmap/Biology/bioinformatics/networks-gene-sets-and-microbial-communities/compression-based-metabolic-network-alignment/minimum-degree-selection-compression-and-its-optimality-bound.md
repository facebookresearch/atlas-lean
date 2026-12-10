# Minimum-degree selection compression and its optimality bound

**Setting.** A metabolic network is represented as a directed graph $P=(V,E)$ on reactions, with an edge $v_i\to v_j$ iff some output compound of $v_i$ is an input of $v_j$. One *compression level* turns $P^{x-1}$ into $P^x$ by a sequence of steps, each merging two adjacent nodes of $P^{x-1}$ that have not yet been merged at this level into a supernode, until no such pair remains; nodes left unmerged are carried over. After $c$ levels every node of $P^c$ contains between $1$ and $2^c$ reactions.

**Minimum-degree selection (MDS).** At each step, the degree of a non-compressed node counts only edges to other non-compressed nodes; MDS picks a non-compressed node $v_a$ of minimum positive degree and merges it with a non-compressed neighbour $v_b$. Let $\mathrm{MDS}(C,\ast)$ and $\mathrm{OPT}(C,\ast)$ denote the number of merges made by MDS and by an optimal compression (maximum number of merges at the level).

**Lemma 1.** If the current state of a connected component has a non-compressed node of degree one, the MDS step is optimal: $\mathrm{OPT}(C_i^x)=1+\mathrm{OPT}(C_{i+1}^x)$.

**Lemma 2.** If the minimum degree is greater than one, the MDS step loses at most one merge: $\mathrm{OPT}(C_i^x)\le 2+\mathrm{OPT}(C_{i+1}^x)$.

**Theorem 1 (optimality bound for MDS), part 1.** Let $P$ have connected components $C_1,\dots,C_r$ and let $c\ge 1$ be the number of levels. Then $\mathrm{OPT}(C^{x-1},\ast^x)\le 2\,\mathrm{MDS}(C^{x-1},\ast^x)$ for each component $C$ and each level $x=1,\dots,c$.

## Remarks

**The source's version.** Ay, Dang and Kahveci define optimality: "We say that a compression is *optimal* if the resulting compressed network contains the smallest number of nodes among all possible compressions with the restriction that each non-compressed node can be merged with at most one other non-compressed node at each compression level." (Methods, "Optimality analysis for MDS"). Their Theorem 1 reads: "Let $P$ be a metabolic network with $r$ connected components $C_1=(\hat V^1,\hat E^1),\dots,C_r=(\hat V^r,\hat E^r)$ such that $P=\bigcup_{j=1}^r C_j$ and $c$ be a positive integer given as the desired number of compression levels. Let $C=(\hat V,\hat E)$ denote an arbitrary connected component of $P$. Also, let $s$ represent the number of intermediate steps for which no non-compressed nodes with degree one is found during the compression from $P$ to $P^c$ by the MDS method. Then, each of the following statements hold: 1. $OPT(C^{x-1},*^x)\le 2\,MDS(C^{x-1},*^x)$ for $x=1,\dots,c$. 2. $OPT(P,*^c)\le s+MDS(P,*^c)$ 3. $OPT(P,*^c)\le\min\{2\,MDS(P,*^c),\ s+MDS(P,*^c)\}$." (Methods, "Optimality analysis for MDS", Theorem 1). The statement above omits the source's parts 2 and 3; the source states them with OPT over all compressions.

## Sources

- Ay F, Dang M, Kahveci T, "Metabolic network alignment in large scale by network compression", *BMC Bioinformatics* 13 (Suppl. 3) (2012), S2, compression method (Methods, "Minimum degree selection (MDS) method"), Lemma 1, Lemma 2, Theorem 1 and the definition of an optimal compression ("Optimality analysis for MDS"), <https://doi.org/10.1186/1471-2105-13-s3-s2>, PMCID PMC3402922.
