# Polynomial-time MUB for bounded width

Minimum Uncovering Branching (MUB) is a hard optimization problem that arises when reconstructing perfect phylogenies from mixed tumor samples. This page asks how fast MUB can be solved exactly when the poset of column supports has bounded width.

**Setting.** A binary matrix $M \in \{0,1\}^{m\times n}$ records which of $m$ tumor samples (rows) carry which of $n$ somatic mutations (columns). The [support](col-support.md) of column $c$ is the set of rows with a $1$ in $c$. The [*containment digraph*](containment-digraph.md) $D_M$ has the distinct supports as vertices and an arc $u \to v$ whenever $u \subsetneq v$. It is the strict poset $P_M$ of supports under inclusion, and $\operatorname{wd}(D_M) = \operatorname{wd}(M)$ is its width (largest antichain, that is, the largest set of pairwise incomparable supports). A *branching* $B$ of $D_M$ is a set of arcs with at most one outgoing arc per vertex, so each non-maximal support is assigned to at most one superset. A row $r \in v$ is *uncovered in $v$* if no $u$ with $(u,v) \in B$ contains $r$, and $U(B)$ is the set of [uncovered pairs](uncovered-pairs.md) $(r,v)$. The [*uncovering number*](min-uncovered-pairs.md) is $\beta(M) = \min_B |U(B)|$ (Minimum Uncovering Branching, MUB). MUB is [equivalent](conflict-free-row-splits-of-tumor-mixture-matrices/conflict-free-row-splits-are-minimum-uncovering-branchings.md) to the Minimum Conflict-free Row Split (MCRS) problem.

**Theorem.** $\beta(M)$ can be computed in time

$$O\!\left(n^{\operatorname{wd}(D_M)(\operatorname{wd}(D_M)+1)}\big(\operatorname{wd}(D_M)^4 + n^{2+o(1)}\big) + n^2 m\right),$$

so MUB is polynomial for every fixed width.

## Depends on

- [Support of a column of a binary matrix](col-support.md)
- [Containment Digraph](containment-digraph.md)
- [Uncovered Pairs](uncovered-pairs.md)
- [Min Uncovered Pairs](min-uncovered-pairs.md)
- [Conflict-free row splits are minimum uncovering branchings](conflict-free-row-splits-of-tumor-mixture-matrices/conflict-free-row-splits-are-minimum-uncovering-branchings.md)

## Proof depends on

- [Computing the antichain lower bound alpha_w](computing-the-antichain-lower-bound-alpha-w.md)

## Remarks

MUB is APX-hard already on instances of height $2$; see [Approximability of minimum conflict-free row split](conflict-free-row-splits-of-tumor-mixture-matrices/approximability-of-minimum-conflict-free-row-split.md). The source's claims beyond the statement above. The source credits this hardness to earlier work (Abstract; Section 1).

## Sources

- N. Baghirova, E. Galby and M. Milanič, "Perfect phylogenies via the Minimum Uncovering Branching problem: efficiently solvable cases", *IEEE Transactions on Computational Biology and Bioinformatics* 22(5) (2025), 2043–2056, Abstract, Section 1, Theorem 4.8, <https://doi.org/10.1109/tcbbio.2025.3580476> (preprint arXiv:2506.18578; locators refer to the arXiv version).
