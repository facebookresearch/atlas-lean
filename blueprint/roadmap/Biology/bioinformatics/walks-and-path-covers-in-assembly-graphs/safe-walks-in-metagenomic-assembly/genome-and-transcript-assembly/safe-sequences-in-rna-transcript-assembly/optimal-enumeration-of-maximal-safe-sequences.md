# Optimal enumeration of maximal safe sequences

This page asks how fast all maximal safe sequences for path covers of an $s$-$t$ DAG can be listed without repetition. It also asks how compactly they can be stored with the source-dominator and sink-dominator trees.

**Setting.** An $s$-$t$ DAG $G = (N,A)$ with $n$ nodes and $m$ arcs is a directed acyclic graph with a unique source $s$ and a unique sink $t$, in which every node is reachable from $s$ and reaches $t$. A **path cover** is a set of $s$-$t$ paths covering every node. A sequence $X$ of nodes is **safe** if, in every path cover, some path contains $X$ as a (not necessarily contiguous) subsequence. It is **maximal** if it is not a proper subsequence of another safe sequence. A $u$-$v$ **cutnode** is a node lying on every $u$-$v$ path. For a node $u$, let $\mathrm{extension}(u)$ be the concatenation of the $s$-$u$ cutnodes and the $u$-$t$ cutnodes.

In the $s$-dominator tree, which is rooted at $s$, the ancestors of $v$ are exactly the $s$-$v$ cutnodes. The $t$-dominator tree, which is rooted at $t$, records the $v$-$t$ cutnodes in the same way. Here the two dominator trees are those of the compressed graph of $G$, in which every maximal unitary path is contracted into one node. So $\mathrm{extension}(u)$ is read off as the two leaf-to-root paths from $u$. Let $o$ be the sum of the lengths of all maximal safe sequences.

**Theorem.** For an $s$-$t$ DAG $G$ with $n$ nodes and $m$ arcs, the maximal safe sequences have an $O(n)$-size representation by leaf-to-root paths of the two dominator trees, buildable in $O(n+m)$ time, and they can be enumerated without duplicates in output-sensitive optimal time $O(m + o)$, where $o$ is their total length.

## Sources

- Francisco Sena, Romeo Rizzi and Alexandru I. Tomescu, "Safe Sequences via Dominators in DAGs for Path-Covering Problems", ESA 2025, LIPIcs 351, paper 55; preprint arXiv:2411.03871 (2024), Section 1, Theorem 3 (Enumeration of maximal safe sequences), <https://doi.org/10.48550/arXiv.2411.03871>.
