# Maximal safe sequences and dominator-tree leaves

This page asks which nodes of a compressed $s$-$t$ DAG give exactly the maximal safe sequences for path covers when they are extended by their cutnodes. It also asks how the source-dominator and sink-dominator trees identify these nodes.

**Setting.** An $s$-$t$ DAG $G = (N,A)$ with $n$ nodes and $m$ arcs is a directed acyclic graph with a unique source $s$ and a unique sink $t$, in which every node is reachable from $s$ and reaches $t$. A **path cover** is a set of $s$-$t$ paths covering every node. A sequence $X$ of nodes is **safe** if, in every path cover, some path contains $X$ as a (not necessarily contiguous) subsequence. It is **maximal** if it is not a proper subsequence of another safe sequence. A $u$-$v$ **cutnode** is a node lying on every $u$-$v$ path. For a node $u$, let $\mathrm{extension}(u)$ be the concatenation of the $s$-$u$ cutnodes and the $u$-$t$ cutnodes, in path order and with $u$ taken once.

The $s$-dominator tree has node set $N$ and root $s$. The parent of $v \neq s$ is its immediate $s$-dominator, which is the $s$-$v$ cutnode other than $v$ that every other such cutnode precedes. So the ancestors of $v$ are exactly the $s$-$v$ cutnodes. The $t$-dominator tree, rooted at $t$, records the $v$-$t$ cutnodes in the same way. A leaf is a node with no children.

Let $N^+_u$ be the set of out-neighbours of $u$, and let $N^-_v$ be the set of in-neighbours of $v$. An $s$-$t$ DAG is **compressed** when unitary arcs $uv$ with $N^+_u = \{v\}$ and $N^-_v = \{u\}$ are contracted. In other words, every maximal unitary path is contracted into one node. The compressed graph is computable in $O(n+m)$ time.

**Theorem.** In a compressed $s$-$t$ DAG (unitary arcs $uv$ with $N^+_u = \{v\}$, $N^-_v = \{u\}$ contracted), $\mathrm{extension}(u)$ is a maximal safe sequence iff $u$ is a leaf in **both** the $s$-dominator tree and the $t$-dominator tree.

## Expansion

Maximality corresponds to choosing $v$ as deep as possible in both dominator trees at once; compression removes the ambiguity caused by unitary paths, along which all nodes have the same extension.

## Sources

- Francisco Sena, Romeo Rizzi and Alexandru I. Tomescu, "Safe Sequences via Dominators in DAGs for Path-Covering Problems", ESA 2025, LIPIcs 351, paper 55; preprint arXiv:2411.03871 (2024), Section 3.3, Theorem 4 (Characterization of maximal safe sequences), <https://doi.org/10.48550/arXiv.2411.03871>.
