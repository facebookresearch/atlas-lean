# Polynomial-time algorithm for non-branching OOS

This page concerns a special case of the orientation of ordered scaffolds (OOS) problem. In this case the orientation evidence ties each scaffold to at most two other scaffolds. The page asks how fast this case can be solved.

**Setting.** A draft genome consists of scaffolds $s_1,\dots,s_n$ whose order along the chromosomes is known (for instance from FISH or Hi-C), while their strands may be unknown. An *assembly* $\mathcal A$ is a set of *assembly points* (adjacencies) $p=(s_i,s_j)$, and $S(\mathcal A)$ is the set of scaffolds that appear in its assembly points. Each point is *oriented*, *semi-oriented* or *unoriented* according to whether the strands of both, one or neither of its scaffolds are specified. A *realization* of an assembly point $p$ is an oriented assembly point obtained from $p$ by orienting its unoriented scaffolds; $R(p)$ is the set of them ($1$, $2$ or $4$ elements). A realization of $\mathcal A$ replaces each assembly point $p$ by one element of $R(p)$. A realization of $\mathcal A$ is non-conflicting if, in the scaffold assembly graph (vertices $s^h,s^t$ for scaffold heads and tails, directed scaffold edges $s^t\to s^h$, and undirected adjacency edges), every vertex has at most one adjacency. Let $\overline{\mathcal R}(\mathcal A)$ denote the non-conflicting realizations.

**Standing assumption: $\mathcal A$ is proper.** No assembly point of $\mathcal A$ is a refinement of another ($R(p)\subsetneq R(q)$), and $\mathcal A$ contains no two assembly points on the same scaffold pair $\{s_i,s_j\}$ that differ only in the orientation of one or both scaffolds in the ways the source excludes (for instance $(\vec s_i,s_j)$ together with $(s_i,\vec s_j)$ when $s_i$ or $s_j$ lies in a further assembly point, which the source replaces by $(\vec s_i,\vec s_j)$, and the analogous pairs of differently oriented points on one scaffold pair listed in its Section 2); the source merges or discards such points before any analysis.

**Order graph.** The order graph $\mathrm{OG}(\mathcal A)$ is the undirected multigraph on the scaffolds $S(\mathcal A)$ with one edge $\{s_i,s_j\}$ for each assembly point $(s_i,s_j)\in\mathcal A$, so two assembly points on the same scaffold pair give two parallel edges. The same construction applied to any set $\mathcal O$ of assembly points gives $\mathrm{OG}(\mathcal O)$.

**Problem (OOS).** Given $\mathcal A$ with $\overline{\mathcal R}(\mathcal A)\ne\varnothing$ and a (weighted) set $\mathcal O$ of assembly points on its scaffolds, from paired-end reads, long reads or homology, find $\bar{\mathcal A}\in\overline{\mathcal R}(\mathcal A)$ maximizing the total weight of points of $\mathcal O$ whose orientation is consistent with $\bar{\mathcal A}$, i.e. realized by a path in the scaffold assembly graph of $\bar{\mathcal A}$ with matching end directions.

**Constraint graph.** The contracted order graph (constraint graph) $\mathrm{COG}(\mathcal O)$ is obtained from $\mathrm{OG}(\mathcal O)$ by replacing all parallel edges with single edges. The degree of a vertex of $\mathrm{COG}(\mathcal O)$ is its number of incident edges there, and $\mathrm{COG}(\mathcal O)$ is *non-branching* if every vertex has degree at most $2$ in it.

**Theorem.** (Non-branching OOS) If the constraint graph $\mathrm{COG}(\mathcal O)$ is non-branching, so that each scaffold's orientation is constrained relative to at most two others, OOS is solvable in polynomial time.

## Expansion

Once the order is fixed, each scaffold contributes one binary variable (its strand), and each constraint in $\mathcal O$ asks two of these variables to be equal or different. This explains why constraints that form only paths and cycles can be optimized by dynamic programming along them. The algorithm is implemented in the CAMSA framework for comparative scaffold assembly.

## Sources

- Sergey Aganezov, Pavel Avdeyev, Nikita Alexeev, Yongwu Rong and Max A. Alekseyev, "Orienting Ordered Scaffolds: Complexity and Algorithms", SN Computer Science 3 (2022), 308, <https://doi.org/10.1007/s42979-022-01198-7>; numbering as in arXiv:1911.11190 (v1, 2019), the version read: Section 3.4 (Algorithms for the NOOS and the OOS), Theorem 14, <https://doi.org/10.48550/arXiv.1911.11190>.
