# Antichain lower bounds on the uncovering number

Minimum Uncovering Branching (MUB) is an optimization problem on binary mutation matrices that arises when reconstructing perfect phylogenies from tumor samples. This page compares that optimum with lower bounds built from antichains of the poset of column supports.

**Setting.** A binary matrix $M \in \{0,1\}^{m\times n}$ records which of $m$ tumor samples (rows) carry which of $n$ somatic mutations (columns). The [support](col-support.md) of column $c$ is the set of rows with a $1$ in $c$. The [*containment digraph*](containment-digraph.md) $D_M$ has the distinct supports as vertices and an arc $u \to v$ whenever $u \subsetneq v$. It is the strict poset $P_M$ of supports under inclusion. The width of a poset is the size of its largest antichain, which is a set of pairwise incomparable elements. A *branching* $B$ of $D_M$ is a set of arcs with at most one outgoing arc per vertex, so each non-maximal support is assigned to at most one superset. A row $r \in v$ is *uncovered in $v$* if no $u$ with $(u,v) \in B$ contains $r$, and $U(B)$ is the set of [uncovered pairs](uncovered-pairs.md) $(r,v)$. The [*uncovering number*](min-uncovered-pairs.md) is $\beta(M) = \min_B |U(B)|$ (Minimum Uncovering Branching, MUB). $\beta_\ell(M)$ is the minimum over *linear* branchings, which also have at most one incoming arc per vertex and correspond bijectively to [chain partitions](chain-partition.md) of $D_M$. MUB is [equivalent](conflict-free-row-splits-of-tumor-mixture-matrices/conflict-free-row-splits-are-minimum-uncovering-branchings.md) to the Minimum Conflict-free Row Split (MCRS) problem.

Let $D_{M,r}$ be the subposet of supports containing row $r$, and let $\operatorname{wd}(D_{M,r})$ be its width. Let $W(M) = \sum_{r} \operatorname{wd}(D_{M,r})$, and let $\alpha_w(M)$ be the maximum of $\sum_{v \in X}|v|$ over antichains $X$ of $D_M$, where $|v|$ is the number of rows in support $v$.

**Theorem.** For every binary matrix $M$,

$$\alpha_w(M) \;\le\; W(M) \;\le\; \beta(M) \;\le\; \beta_\ell(M).$$

## Depends on

- [Support of a column of a binary matrix](col-support.md)
- [Containment Digraph](containment-digraph.md)
- [Uncovered Pairs](uncovered-pairs.md)
- [Min Uncovered Pairs](min-uncovered-pairs.md)
- [Chain Partition](chain-partition.md)
- [Conflict-free row splits are minimum uncovering branchings](conflict-free-row-splits-of-tumor-mixture-matrices/conflict-free-row-splits-are-minimum-uncovering-branchings.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Corollary 3.3 rewrites the Hajirasouliha–Raphael bound on split rows by chromatic numbers of conflict graphs (Theorem 3.1) via Lemma 3.2, which shows that the conflict graph $G_{M,r}$ of row $r$ has chromatic number $\chi(G_{M,r}) = \operatorname{wd}(D_{M,r})$ (Section 3).

## Sources

- N. Baghirova, E. Galby and M. Milanič, "Perfect phylogenies via the Minimum Uncovering Branching problem: efficiently solvable cases", *IEEE Transactions on Computational Biology and Bioinformatics* 22(5) (2025), 2043–2056, Section 1 (equivalence with MCRS), Section 3, chain of inequalities (Corollaries 3.3 and 3.5), <https://doi.org/10.1109/tcbbio.2025.3580476> (preprint arXiv:2506.18578; locators refer to the arXiv version).
- I. Hajirasouliha and B. J. Raphael, "Reconstructing mutational history in multiply sampled tumors using perfect phylogeny mixtures", WABI 2014, LNCS 8701, the lower bound on split rows by chromatic numbers of conflict graphs, <https://doi.org/10.1007/978-3-662-44753-6_27>.
