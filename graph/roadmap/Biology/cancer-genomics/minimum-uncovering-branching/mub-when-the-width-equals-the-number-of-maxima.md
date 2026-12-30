# MUB when the width equals the number of maxima

This page looks at binary mutation matrices whose poset of column supports has as many maximal elements as its width. It asks what then holds for the lower bounds on the Minimum Uncovering Branching optimum, and how fast an optimal branching can be computed.

**Setting.** A binary matrix $M \in \{0,1\}^{m\times n}$ records which of $m$ tumor samples (rows) carry which of $n$ somatic mutations (columns). The [support](col-support.md) of column $c$ is the set of rows with a $1$ in $c$. The [*containment digraph*](containment-digraph.md) $D_M$ has the distinct supports as vertices and an arc $u \to v$ whenever $u \subsetneq v$. It is the strict poset $P_M$ of supports under inclusion, and $\operatorname{wd}(M)$ is its width (largest antichain). A maximal element of $P_M$ is a support contained in no other support. A *branching* $B$ of $D_M$ is a set of arcs with at most one outgoing arc per vertex, so each non-maximal support is assigned to at most one superset. A row $r \in v$ is *uncovered in $v$* if no $u$ with $(u,v) \in B$ contains $r$, and $U(B)$ is the set of [uncovered pairs](uncovered-pairs.md) $(r,v)$. The [*uncovering number*](min-uncovered-pairs.md) is $\beta(M) = \min_B |U(B)|$ (Minimum Uncovering Branching, MUB). A branching attaining it is *optimal*. $\beta_\ell(M)$ is the minimum over *linear* branchings, which also have at most one incoming arc per vertex and correspond bijectively to [chain partitions](chain-partition.md) of $D_M$. MUB is [equivalent](conflict-free-row-splits-of-tumor-mixture-matrices/conflict-free-row-splits-are-minimum-uncovering-branchings.md) to the Minimum Conflict-free Row Split (MCRS) problem.

Let $D_{M,r}$ be the subposet of supports containing row $r$, and let $W(M) = \sum_{r} \operatorname{wd}(D_{M,r})$. Let $\alpha_w(M)$ be the maximum of $\sum_{v \in X}|v|$ over antichains $X$ of $D_M$, where $|v|$ is the number of rows in $v$.

**Theorem.** If $P_M$ has exactly $q = \operatorname{wd}(M)$ maximal elements, then $\alpha_w(M) = W(M) = \beta(M) = \beta_\ell(M)$, and an optimal branching can be computed in time $O(n^2(m + n^{o(1)}))$.

## Depends on

- [Support of a column of a binary matrix](col-support.md)
- [Containment Digraph](containment-digraph.md)
- [Uncovered Pairs](uncovered-pairs.md)
- [Min Uncovered Pairs](min-uncovered-pairs.md)
- [Chain Partition](chain-partition.md)
- [Conflict-free row splits are minimum uncovering branchings](conflict-free-row-splits-of-tumor-mixture-matrices/conflict-free-row-splits-are-minimum-uncovering-branchings.md)

## Proof depends on

- [Antichain lower bounds on the uncovering number](antichain-lower-bounds-on-the-uncovering-number.md)

## Sources

- N. Baghirova, E. Galby and M. Milanič, "Perfect phylogenies via the Minimum Uncovering Branching problem: efficiently solvable cases", *IEEE Transactions on Computational Biology and Bioinformatics* 22(5) (2025), 2043–2056, Section 1 (equivalence with MCRS), Theorem 4.2 (Section 4.1), <https://doi.org/10.1109/tcbbio.2025.3580476> (preprint arXiv:2506.18578; locators refer to the arXiv version).
