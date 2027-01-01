# Polynomial-time geodesics in tree space (Owen–Provan)

The Billera–Holmes–Vogtmann [tree space](../../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space.md) $\mathcal T_n$ with its [path-length distance](../../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/bhv-dist.md) is [CAT(0)](../../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space-is-cat0.md), so any two trees $T$, $T'$ are joined by a [unique geodesic](../../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space-geodesic-unique.md) (Owen and Provan 2011, Section 2.2, recalling Billera, Holmes and Vogtmann). Owen and Provan give an algorithm that computes this geodesic.

Let $E$ and $E'$ be the sets of interior edges of $T$ and $T'$, and suppose first that both are nonempty, that no edge of $T$ is compatible with all of $E'$, and that no edge of $T'$ is compatible with all of $E$; in particular the trees have no common edges. For an edge set $A$ write $\|A\|$ for the Euclidean norm of the vector of lengths of the edges in $A$. A support $(\mathcal A, \mathcal B)$ consists of partitions $A_1, \dots, A_k$ of $E$ and $B_1, \dots, B_k$ of $E'$ into nonempty blocks satisfying

- (P1) for each $i > j$, $A_i$ is compatible with $B_j$; and
- (P2) $\|A_1\|/\|B_1\| \le \|A_2\|/\|B_2\| \le \dots \le \|A_k\|/\|B_k\|$, with equality allowed.

Condition (P1) makes the orthants $\mathcal O(B_1 \cup \dots \cup B_i \cup A_{i+1} \cup \dots \cup A_k)$ form a path space, and a support satisfying (P1) and (P2) determines a proper path through it. By Theorem 2.3 the geodesic is a proper path for some support satisfying (P1) and (P2). Theorem 2.5 states that a proper path with support satisfying (P1) and (P2) is the geodesic if and only if (P3) holds: no support pair $(A_i, B_i)$ admits partitions $A_i = C_1 \cup C_2$ and $B_i = D_1 \cup D_2$, empty blocks allowed, with $C_2$ compatible with $D_1$ and $\|C_1\|\,\|D_2\| < \|C_2\|\,\|D_1\|$. (With nonempty blocks only, the condition would hold vacuously whenever $A_i$ or $B_i$ is a single edge.) Without the ordering inequality (P2), condition (P3) alone does not certify a geodesic. The GTP algorithm starts from the cone path, checks (P3) by solving an extension problem, a minimum-weight vertex cover in a bipartite incompatibility graph computed by max-flow, and refines the support while keeping (P1) and (P2) (Lemma 3.4); by Theorem 3.5 it finds the geodesic in $O(n^4)$ time. For arbitrary trees, first separate off every edge of either tree that is compatible with all edges of the other: its length, taken to be zero in a tree that lacks it, moves linearly along the geodesic. If no interior edges remain in either tree, the geodesic is this linear motion; otherwise the remaining edges satisfy the assumption above. Section 4 extends the algorithm to trees with common edges, including leaf edges, by splitting both trees at the common edges, running the algorithm on each pair of disjoint subtrees, and moving the common edge lengths linearly.

## Depends on


- [Tree Space](../../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space.md)
- [Bhv Dist](../../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/bhv-dist.md)
- [The space of phylogenetic trees is CAT(0)](../../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space-is-cat0.md)
- [Geodesics in tree space are unique](../../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space-geodesic-unique.md)
- [Proper paths in BHV tree space](bhv-proper-path.md)
- [Incompatibility graph of two BHV edge sets](bhv-incompatibility-graph.md)

## Expansion

1. Derive the proper-path leg description and length formula in terms of the support-block norms (Theorem 2.4).
2. Prove the reduction that separates off the splits compatible with the whole opposite tree as linear coordinates, including the case in which no other interior edges remain. For the remaining trees, show that the geodesic admits a support with nonempty blocks satisfying (P1) and (P2) (Theorem 2.3), and prove the full (P3) characterization of a proper path, including ties in (P2) (Theorem 2.5).
3. Complete the Extension Problem decision procedure: pass from the criterion for a specified nontrivial refinement to a minimum-weight-cover test, account for covers with empty blocks and ratios with zero denominators, and justify the bipartite max-flow construction and its running time (Lemma 3.3).
4. Specify the GTP algorithm from the cone path, show that its minimum-cover refinements preserve (P1) and (P2), in particular the ratio order in Lemma 3.4, and establish correctness and the $O(n^4)$ bound (Theorem 3.5).
5. Justify the Section 4 extension: split at common interior edges, solve and synchronize the resulting disjoint subtree problems, and reassemble with linear interpolation of common interior and leaf-edge lengths.

## Proof depends on

- [Local geodesics in CAT(0) spaces are geodesics](cat0-local-geodesics-are-geodesics.md)
- [Weighted-cover threshold for a nontrivial BHV refinement](bhv-extension-cover-threshold.md)

## Sources

- M. Owen and J. S. Provan, A fast algorithm for computing geodesic distances in tree space, IEEE/ACM Trans. Comput. Biol. Bioinform. 8 (2011), 2–13, Sections 2.2–2.3 and 4, Theorems 2.3, 2.5 and 3.5. <https://arxiv.org/abs/0907.3942>
