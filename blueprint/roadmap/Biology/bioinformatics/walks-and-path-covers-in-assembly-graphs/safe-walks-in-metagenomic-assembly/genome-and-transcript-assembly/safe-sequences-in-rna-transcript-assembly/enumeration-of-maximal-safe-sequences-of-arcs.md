# Enumeration of maximal safe sequences of arcs

This page considers path covers of the arcs of an $s$-$t$ DAG and sequences of arcs that are safe for them. It asks how fast the maximal safe sequences of arcs can be listed without repetition, and how compactly they can be stored.

**Setting.** An $s$-$t$ DAG $G = (N,A)$ with $n$ nodes and $m$ arcs is a directed acyclic graph with a unique source $s$ and a unique sink $t$, in which every node is reachable from $s$ and reaches $t$. Parallel arcs are allowed. An arc $uv$ reaches an arc $xy$ if $v$ reaches $x$. A sequence of arcs $X = a_1,\dots,a_k$ is a sequence in which each arc reaches the next one. $X$ is contained in a sequence $Y$ if each arc of $X$ is in $Y$. A **path cover** of the arcs is a set of $s$-$t$ paths such that every arc lies on some path. A sequence of arcs is **safe** if it is a subsequence of some path in every such path cover. It is **maximal** if it is not a proper subsequence of another safe sequence of arcs. Let $o$ be the total length of all the maximal safe sequences of arcs.

**Theorem.** Let $G$ be an $s$-$t$ DAG with $n$ nodes and $m$ arcs. Analogous enumeration results hold for covers of the arcs. All maximal safe sequences of arcs can be output with no duplicates in output-optimal time $O(m+o)$, where $o$ is the total length of all the maximal safe sequences of arcs. These sequences also have a linear-size representation.

## Sources

- Francisco Sena, Romeo Rizzi and Alexandru I. Tomescu, "Safe Sequences via Dominators in DAGs for Path-Covering Problems", ESA 2025, LIPIcs 351, paper 55 (remark after Theorem 3); preprint arXiv:2411.03871 (2024), appendix on arc path covers, theorem "Representation and optimal enumeration of safe sequences of arcs", <https://doi.org/10.48550/arXiv.2411.03871>.
