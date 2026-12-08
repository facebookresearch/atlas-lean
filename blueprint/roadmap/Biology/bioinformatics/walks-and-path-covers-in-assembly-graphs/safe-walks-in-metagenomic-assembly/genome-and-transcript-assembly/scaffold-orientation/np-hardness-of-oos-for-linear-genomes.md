# NP-hardness of OOS for linear genomes

This page asks how hard the orientation of ordered scaffolds (OOS) problem is when the known order of the scaffolds forms linear chromosomes. The strands of the scaffolds must be chosen to agree with as much weighted orientation evidence as possible.

**Setting.** A draft genome consists of scaffolds $s_1,\dots,s_n$ whose order along the chromosomes is known (for instance from FISH or Hi-C), while their strands may be unknown. An *assembly* $\mathcal A$ is a set of *assembly points* (adjacencies) $p=(s_i,s_j)$, and $S(\mathcal A)$ is the set of scaffolds that appear in its assembly points. Each point is *oriented*, *semi-oriented* or *unoriented* according to whether the strands of both, one or neither of its scaffolds are specified. A *realization* of an assembly point $p$ is an oriented assembly point obtained from $p$ by orienting its unoriented scaffolds; $R(p)$ is the set of them ($1$, $2$ or $4$ elements). A realization of $\mathcal A$ replaces each assembly point $p$ by one element of $R(p)$. A realization of $\mathcal A$ is non-conflicting if, in the scaffold assembly graph (vertices $s^h,s^t$ for scaffold heads and tails, directed scaffold edges $s^t\to s^h$, and undirected adjacency edges), every vertex has at most one adjacency. Let $\overline{\mathcal R}(\mathcal A)$ denote the non-conflicting realizations.

**Standing assumption: $\mathcal A$ is proper.** No assembly point of $\mathcal A$ is a refinement of another ($R(p)\subsetneq R(q)$), and $\mathcal A$ contains no two assembly points on the same scaffold pair $\{s_i,s_j\}$ that differ only in the orientation of one or both scaffolds in the ways the source excludes (for instance $(\vec s_i,s_j)$ together with $(s_i,\vec s_j)$ when $s_i$ or $s_j$ lies in a further assembly point, which the source replaces by $(\vec s_i,\vec s_j)$, and the analogous pairs of differently oriented points on one scaffold pair listed in its Section 2); the source merges or discards such points before any analysis.

**Order graph.** The order graph $\mathrm{OG}(\mathcal A)$ is the undirected multigraph on the scaffolds $S(\mathcal A)$ with one edge $\{s_i,s_j\}$ for each assembly point $(s_i,s_j)\in\mathcal A$, so two assembly points on the same scaffold pair give two parallel edges.

**Linear genomes.** $\mathcal A$ is a *linear genome* with unknown scaffold orientations when it gives the order of the scaffolds along linear chromosomes, possibly without their strands, so that $\mathrm{OG}(\mathcal A)$ is a collection of paths.

**Problem (OOS).** Given $\mathcal A$ with $\overline{\mathcal R}(\mathcal A)\ne\varnothing$ and a (weighted) set $\mathcal O$ of assembly points on its scaffolds, from paired-end reads, long reads or homology, find $\bar{\mathcal A}\in\overline{\mathcal R}(\mathcal A)$ maximizing the total weight of points of $\mathcal O$ whose orientation is consistent with $\bar{\mathcal A}$, i.e. realized by a path in the scaffold assembly graph of $\bar{\mathcal A}$ with matching end directions.

**Theorem.** OOS is NP-hard, already when $\mathcal A$ is a linear genome with unknown scaffold orientations.

## Expansion

Once the order is fixed, each scaffold contributes one binary variable (its strand), and each constraint in $\mathcal O$ asks two of these variables to be equal or different. OOS is therefore a weighted maximum-agreement problem on signed pairwise constraints. This explains why the problem is hard in general.

## Sources

- Sergey Aganezov, Pavel Avdeyev, Nikita Alexeev, Yongwu Rong and Max A. Alekseyev, "Orienting Ordered Scaffolds: Complexity and Algorithms", SN Computer Science 3 (2022), 308, <https://doi.org/10.1007/s42979-022-01198-7>; numbering as in arXiv:1911.11190 (v1, 2019), the version read: Section 3.3, Lemma 6, <https://doi.org/10.48550/arXiv.1911.11190>.
