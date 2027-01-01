# Computing the antichain lower bound alpha_w

The weighted antichain value $\alpha_w(M)$ of a binary mutation matrix serves as a lower bound in the Minimum Uncovering Branching problem. This page asks how fast it can be computed from the matrix.

**Setting.** A binary matrix $M \in \{0,1\}^{m\times n}$ records which of $m$ tumor samples (rows) carry which of $n$ somatic mutations (columns). The [support](col-support.md) of column $c$ is the set of rows with a $1$ in $c$, and $|v|$ is the number of rows in support $v$. The [*containment digraph*](containment-digraph.md) $D_M$ has the distinct supports as vertices and an arc $u \to v$ whenever $u \subsetneq v$. $A(D_M)$ is its set of arcs. An antichain of $D_M$ is a set of pairwise incomparable supports. $\alpha_w(M)$ is the maximum of $\sum_{v \in X}|v|$ over antichains $X$ of $D_M$.

**Theorem.** Given $M \in \{0,1\}^{m\times n}$, the containment digraph $D_M$ can be computed in time $O(n^2 m)$. A maximum-weight antichain of $D_M$, with each vertex $v$ weighted by $|v|$, can be found in time $O(\lvert A(D_M)\rvert^{1+o(1)})$ by a reduction to a minimum-flow problem, which the source credits to Möhring and which reduces to maximum flow, solved with the almost-linear-time maximum-flow algorithm the source cites. Hence the lower bound $\alpha_w(M)$ is computable in polynomial time.

## Depends on

- [Support of a column of a binary matrix](col-support.md)
- [Containment Digraph](containment-digraph.md)

## Proof depends on

None.

## Sources

- N. Baghirova, E. Galby and M. Milanič, "Perfect phylogenies via the Minimum Uncovering Branching problem: efficiently solvable cases", *IEEE Transactions on Computational Biology and Bioinformatics* 22(5) (2025), 2043–2056, Section 2 (containment digraph in $O(n^2 m)$, Theorem 2.1) and the remark after Proposition 3.4, <https://doi.org/10.1109/tcbbio.2025.3580476> (preprint arXiv:2506.18578; locators refer to the arXiv version).
