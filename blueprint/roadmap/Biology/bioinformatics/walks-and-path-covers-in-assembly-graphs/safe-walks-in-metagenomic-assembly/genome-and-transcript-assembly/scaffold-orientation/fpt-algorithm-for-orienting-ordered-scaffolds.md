# FPT algorithm for orienting ordered scaffolds

This page concerns the general orientation of ordered scaffolds (OOS) problem. It asks how the running time depends on the structure of the orientation evidence, namely on the unoriented branching vertices of its constraint graph and on its components that contain cycles.

**Setting.** A draft genome consists of scaffolds $s_1,\dots,s_n$ whose order along the chromosomes is known (for instance from FISH or Hi-C), while their strands may be unknown. An *assembly* $\mathcal A$ is a set of *assembly points* (adjacencies) $p=(s_i,s_j)$, and $S(\mathcal A)$ is the set of scaffolds that appear in its assembly points. Each point is *oriented*, *semi-oriented* or *unoriented* according to whether the strands of both, one or neither of its scaffolds are specified. A *realization* of an assembly point $p$ is an oriented assembly point obtained from $p$ by orienting its unoriented scaffolds; $R(p)$ is the set of them ($1$, $2$ or $4$ elements). A realization of $\mathcal A$ replaces each assembly point $p$ by one element of $R(p)$. A realization of $\mathcal A$ is non-conflicting if, in the scaffold assembly graph (vertices $s^h,s^t$ for scaffold heads and tails, directed scaffold edges $s^t\to s^h$, and undirected adjacency edges), every vertex has at most one adjacency. Let $\overline{\mathcal R}(\mathcal A)$ denote the non-conflicting realizations.

**Standing assumption: $\mathcal A$ is proper.** No assembly point of $\mathcal A$ is a refinement of another ($R(p)\subsetneq R(q)$), and $\mathcal A$ contains no two assembly points on the same scaffold pair $\{s_i,s_j\}$ that differ only in the orientation of one or both scaffolds in the ways the source excludes (for instance $(\vec s_i,s_j)$ together with $(s_i,\vec s_j)$ when $s_i$ or $s_j$ lies in a further assembly point, which the source replaces by $(\vec s_i,\vec s_j)$, and the analogous pairs of differently oriented points on one scaffold pair listed in its Section 2); the source merges or discards such points before any analysis.

**Order graph.** The order graph $\mathrm{OG}(\mathcal A)$ is the undirected multigraph on the scaffolds $S(\mathcal A)$ with one edge $\{s_i,s_j\}$ for each assembly point $(s_i,s_j)\in\mathcal A$, so two assembly points on the same scaffold pair give two parallel edges. The same construction applied to any set $\mathcal O$ of assembly points gives $\mathrm{OG}(\mathcal O)$.

**Problem (OOS).** Given $\mathcal A$ with $\overline{\mathcal R}(\mathcal A)\ne\varnothing$ and a (weighted) set $\mathcal O$ of assembly points on its scaffolds, from paired-end reads, long reads or homology, find $\bar{\mathcal A}\in\overline{\mathcal R}(\mathcal A)$ maximizing the total weight of points of $\mathcal O$ whose orientation is consistent with $\bar{\mathcal A}$, i.e. realized by a path in the scaffold assembly graph of $\bar{\mathcal A}$ with matching end directions.

**Constraint graph and its parts.** The contracted order graph (constraint graph) $\mathrm{COG}(\mathcal O)$ is obtained from $\mathrm{OG}(\mathcal O)$ by replacing all parallel edges with single edges. The degree of a vertex is its number of incident edges in $\mathrm{COG}(\mathcal O)$. Let $S_o(\mathcal A)$ be the set of scaffolds whose orientation is the same in every element of $\overline{\mathcal R}(\mathcal A)$. A vertex of $\mathrm{COG}(\mathcal O)$ is *oriented* if it lies in $S_o(\mathcal A)$ and *unoriented* otherwise. It is an *articulation vertex* if its removal increases the number of connected components.

- $\mathrm{BV}(\mathcal O)$ is the set of unoriented branching vertices (unoriented vertices of degree greater than $2$) of $\mathrm{COG}(\mathcal O)$.
- $\mathrm{AV}(\mathcal O)\subseteq\mathrm{BV}(\mathcal O)$ is the set of unoriented articulation vertices of degree at least $3$.
- Breaking $\mathrm{COG}(\mathcal O)$ at the vertices of $\mathrm{AV}(\mathcal O)$, with a copy of each such vertex in every resulting component, gives a set of components. $\mathrm{CC}(\mathcal O)$ is the set of those components that contain at least one cycle.
- $V(c)$ is the vertex set of a component $c$.
- When $\mathrm{CC}(\mathcal O)$ is empty, the maximum defining $\alpha$ below is taken to be $0$ and the factor $|\mathrm{CC}(\mathcal O)|$ is read as $1$, so the bound below becomes $O(|S(\mathcal A)|^2)$, the time the source's proof gives for building the graphs and solving the non-branching paths and cycles.

**Theorem.** (FPT algorithm) In general OOS can be solved in time

$$O\big(2^{\alpha}\,|S(\mathcal A)|^2\,|\mathrm{CC}(\mathcal O)|\big),\qquad \alpha=\max_{c\in\mathrm{CC}(\mathcal O)}|\mathrm{BV}(\mathcal O)\cap V(c)|,$$

with $S(\mathcal A)$, $\mathrm{BV}(\mathcal O)$, $\mathrm{CC}(\mathcal O)$ and $V(c)$ as defined above, including the reading of the bound when $\mathrm{CC}(\mathcal O)$ is empty.

## Expansion

Once the order is fixed, each scaffold contributes one binary variable (its strand), and each constraint in $\mathcal O$ asks two of these variables to be equal or different. Branching vertices are where paths meet, and guessing their orientations ($2^\alpha$ choices per component) splits the remaining structure into non-branching pieces. The algorithm is implemented in the CAMSA framework for comparative scaffold assembly.

## Sources

- Sergey Aganezov, Pavel Avdeyev, Nikita Alexeev, Yongwu Rong and Max A. Alekseyev, "Orienting Ordered Scaffolds: Complexity and Algorithms", SN Computer Science 3 (2022), 308, <https://doi.org/10.1007/s42979-022-01198-7>; numbering as in arXiv:1911.11190 (v1, 2019), the version read: Section 3.4 (Algorithms for the NOOS and the OOS), Theorem 16, <https://doi.org/10.48550/arXiv.1911.11190>.
