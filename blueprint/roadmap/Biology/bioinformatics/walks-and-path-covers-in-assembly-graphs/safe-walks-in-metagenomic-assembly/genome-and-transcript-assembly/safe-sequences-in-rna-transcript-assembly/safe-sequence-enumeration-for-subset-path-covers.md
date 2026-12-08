# Safe sequence enumeration for subset path covers

This page considers path covers of an $s$-$t$ DAG that only have to cover a given subset of nodes. It asks how fast the maximal safe sequences for such covers can be listed without repetition, and how compactly they can be stored.

**Setting.** An $s$-$t$ DAG $G = (N,A)$ with $n$ nodes and $m$ arcs is a directed acyclic graph with a unique source $s$ and a unique sink $t$, in which every node is reachable from $s$ and reaches $t$. For a set $C \subseteq N$, a **$C$-path cover** is a set of $s$-$t$ paths such that each node of $C$ is in some path. A sequence $X$ of nodes is **safe for $C$-path covers** if, in every $C$-path cover, some path contains $X$ as a (not necessarily contiguous) subsequence. It is **maximal** if it is not a proper subsequence of another such safe sequence. Let $o$ be the sum of the lengths of all these maximal safe sequences.

**Theorem.** Analogous enumeration results (output-optimal enumeration and a linear-size representation of the maximal safe sequences) hold for covers of a given subset of nodes. For an $s$-$t$ DAG $G=(N,A)$ with $n$ nodes and $m$ arcs and a set $C \subseteq N$, the following hold. All maximal safe sequences for $C$-path covers can be output with no duplicates in $O(m+o)$ time, where $o$ is their total length. These sequences also have an $O(n)$-size representation that can be built in $O(m+n)$ time.

## Sources

- Francisco Sena, Romeo Rizzi and Alexandru I. Tomescu, "Safe Sequences via Dominators in DAGs for Path-Covering Problems", ESA 2025, LIPIcs 351, paper 55 (remark after Theorem 3); preprint arXiv:2411.03871 (2024), appendix on subset path covers, theorem "Maximal safe sequence enumeration for $C$-path covers", <https://doi.org/10.48550/arXiv.2411.03871>.
