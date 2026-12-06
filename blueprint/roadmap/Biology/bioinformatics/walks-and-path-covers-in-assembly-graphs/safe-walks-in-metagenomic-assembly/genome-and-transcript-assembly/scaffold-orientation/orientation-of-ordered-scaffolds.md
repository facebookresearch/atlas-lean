# Orientation of ordered scaffolds: NP-hardness and tractable cases

**Setting.** A draft genome consists of scaffolds $s_1,\dots,s_n$ whose order along the chromosomes is known (for instance from FISH or Hi-C), while their strands may be unknown. An *assembly* $\mathcal A$ is a set of *assembly points* (adjacencies) $p=(s_i,s_j)$. Each point is *oriented*, *semi-oriented* or *unoriented* according to whether the strands of both, one or neither of its scaffolds are specified. A *realization* of an assembly point $p$ is an oriented assembly point obtained from $p$ by orienting its unoriented scaffolds; $R(p)$ is the set of them ($1$, $2$ or $4$ elements). A realization of $\mathcal A$ replaces each assembly point $p$ by one element of $R(p)$. Two oriented assembly points are *conflicting* if they involve the same extremity (head or tail) of a common scaffold. Two arbitrary assembly points $p,q$ are *conflicting* if every pair in $R(p)\times R(q)$ is conflicting, *semi-conflicting* if some but not all pairs are, and *non-conflicting* otherwise. An assembly is *non-conflicting* if all its pairs of assembly points are non-conflicting, and *semi-conflicting* if all pairs are non-conflicting or semi-conflicting and at least one pair is semi-conflicting. A realization of $\mathcal A$ is non-conflicting if, in the scaffold assembly graph (vertices $s^h,s^t$ for scaffold heads and tails, directed scaffold edges $s^t\to s^h$, and undirected adjacency edges), every vertex has at most one adjacency. Let $\overline{\mathcal R}(\mathcal A)$ denote the non-conflicting realizations.

**Standing assumption: $\mathcal A$ is proper.** No assembly point of $\mathcal A$ is a refinement of another ($R(p)\subsetneq R(q)$), and $\mathcal A$ contains no two assembly points on the same scaffold pair $\{s_i,s_j\}$ that differ only in the orientation of one or both scaffolds in the ways the source excludes (for instance $(\vec s_i,s_j)$ together with $(s_i,\vec s_j)$ when $s_i$ or $s_j$ lies in a further assembly point, which the source replaces by $(\vec s_i,\vec s_j)$, and the analogous pairs of differently oriented points on one scaffold pair listed in its Section 2); the source merges or discards such points before any analysis.

**Order graph.** The order graph $\mathrm{OG}(\mathcal A)$ is the undirected **multigraph** on the scaffolds $S(\mathcal A)$ with one edge $\{s_i,s_j\}$ for each assembly point $(s_i,s_j)\in\mathcal A$, so two assembly points on the same scaffold pair give two parallel edges. The degree $\deg(v)$ of a vertex counts incident edges with multiplicity, and $\mathrm{OG}(\mathcal A)$ is **non-branching** if $\deg(v)\le2$ for every vertex $v$. (Counting multiplicity matters: two assembly points on the same scaffold pair plus a third assembly point on one of those scaffolds give that scaffold degree $3$ and no non-conflicting realization, although its degree in the underlying simple graph is $2$.)

- For a proper assembly, $\overline{\mathcal R}(\mathcal A)\ne\varnothing$ iff $\mathcal A$ is non-conflicting or semi-conflicting and $\mathrm{OG}(\mathcal A)$ is non-branching. In that case $|\overline{\mathcal R}(\mathcal A)|=2^{|S_u(\mathcal A)|}$, where $S_u(\mathcal A)$ is the set of scaffolds whose orientation varies across $\overline{\mathcal R}(\mathcal A)$.

**Problem (OOS).** Given $\mathcal A$ with $\overline{\mathcal R}(\mathcal A)\ne\varnothing$ and a (weighted) set $\mathcal O$ of assembly points on its scaffolds, from paired-end reads, long reads or homology, find $\bar{\mathcal A}\in\overline{\mathcal R}(\mathcal A)$ maximizing the total weight of points of $\mathcal O$ whose orientation is consistent with $\bar{\mathcal A}$, i.e. realized by a path in the scaffold assembly graph of $\bar{\mathcal A}$ with matching end directions.

**Theorem.**

*(1)* OOS is NP-hard, already when $\mathcal A$ is a linear genome or a circular genome with unknown scaffold orientations.

*(2)* OOS decomposes over connected components of $\mathrm{OG}(\mathcal A)$: concatenating optimal solutions of the sub-instances gives an optimal solution.

*(3)* (Non-branching OOS) If the constraint graph $\mathrm{COG}(\mathcal O)$ is non-branching, so that each scaffold's orientation is constrained relative to at most two others, OOS is solvable in polynomial time.

*(4)* (FPT algorithm) In general OOS can be solved in time

$$O\big(2^{\alpha}\,|S(\mathcal A)|^2\,|\mathrm{CC}(\mathcal O)|\big),\qquad \alpha=\max_{c\in\mathrm{CC}(\mathcal O)}|\mathrm{BV}(\mathcal O)\cap V(c)|,$$

where the sets are those of §3.5: $\mathrm{BV}(\mathcal O)$ is the set of unoriented branching vertices (unoriented vertices of degree greater than $2$) of $\mathrm{COG}(\mathcal O)$; $\mathrm{AV}(\mathcal O)\subseteq\mathrm{BV}(\mathcal O)$ is the set of unoriented articulation vertices of degree at least $3$; breaking $\mathrm{COG}(\mathcal O)$ at the vertices of $\mathrm{AV}(\mathcal O)$, with a copy of each such vertex in every resulting component, gives a set of components, and $\mathrm{CC}(\mathcal O)$ is the set of those components that contain at least one cycle; $V(c)$ is the vertex set of a component $c$.

## Remarks

The source notes that "It can be easily seen that a realization of $\mathbb{A}$ may exist only if $\mathbb{A}$ is proper" (Section 3.1, footnote 3); this fails, see the Expansion.

## Expansion

Once the order is fixed, each scaffold contributes one binary variable (its strand), and each constraint in $\mathcal O$ asks two of these variables to be equal or different. OOS is therefore a weighted maximum-agreement problem on signed pairwise constraints. This explains why the problem is hard in general and why constraints that form only paths and cycles can be optimized by dynamic programming along them. Branching vertices are where paths meet, and guessing their orientations ($2^\alpha$ choices per component) splits the remaining structure into non-branching pieces. The results are implemented in the CAMSA framework for comparative scaffold assembly.

The following is derived here, not stated in the source. The assembly $\{(\vec s_1, s_2), (s_1, s_2)\}$ is not proper, since $R((\vec s_1, s_2)) = \{(\vec s_1, \vec s_2), (\vec s_1, \overleftarrow{s_2})\} \subsetneq R((s_1, s_2))$, yet its realization $\{(\vec s_1, \vec s_2), (\overleftarrow{s_1}, \overleftarrow{s_2})\}$, with adjacencies $s_1^h s_2^t$ and $s_1^t s_2^h$, is non-conflicting: each of the four extremities has one adjacency, and the two scaffolds close into a cycle. The pair $(\vec s_1, s_2), (s_1, \vec s_2)$ on its own is proper, since neither of its sets of realizations contains the other and the source excludes such a pair only when $s_1$ or $s_2$ lies in a further assembly point.

## Sources

- Sergey Aganezov, Pavel Avdeyev, Nikita Alexeev, Yongwu Rong and Max A. Alekseyev, "Orienting Ordered Scaffolds: Complexity and Algorithms", SN Computer Science 3 (2022), 308, <https://doi.org/10.1007/s42979-022-01198-7>; numbering as in arXiv:1911.11190 (v1, 2019), the version read: Section 2 (assembly points, conflicting and semi-conflicting points, proper assemblies), Section 3.1 (realizations and its footnote 3, the scaffold assembly graph, the order multigraph $\mathrm{OG}(\mathcal A)$ with degrees counted with multiplicity, Lemma 1, Theorem 2 and its proof, Corollary 3), Sections 3.2–3.3 (problems OOS and NOOS, Theorem 8), Theorems 10, 12–14 and 16, <https://doi.org/10.48550/arXiv.1911.11190>.
