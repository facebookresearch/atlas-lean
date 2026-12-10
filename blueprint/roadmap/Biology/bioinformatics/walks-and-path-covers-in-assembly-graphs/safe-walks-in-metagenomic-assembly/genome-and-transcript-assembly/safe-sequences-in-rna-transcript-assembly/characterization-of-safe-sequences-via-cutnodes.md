# Characterization of safe sequences via cutnodes

This page asks when a sequence of nodes of an $s$-$t$ DAG must appear, in order, in some path of every path cover. Such sequences are parts of transcripts that every solution of a path-covering model of RNA transcript assembly must contain.

**Setting.** An $s$-$t$ DAG $G = (N,A)$ is a directed acyclic graph with a unique source $s$ and a unique sink $t$, in which every node is reachable from $s$ and reaches $t$. A **path cover** is a set of $s$-$t$ paths covering every node. A sequence $X = u_1,\dots,u_\ell$ of nodes, with a $u_i$-$u_{i+1}$ path for each $i$, is contained in a sequence or path $Y$ if every node of $X$ lies in $Y$. $X$ is **safe** if, in every path cover, some path contains $X$ as a (not necessarily contiguous) subsequence. A $u$-$v$ **cutnode** is a node lying on every $u$-$v$ path. The $u$-$v$ cutnodes form a sequence, in the order in which every $u$-$v$ path passes through them.

**Theorem.** For a sequence $X$ of nodes in an $s$-$t$ DAG, the following are equivalent:
1. $X$ is safe for path covers;
2. some node $u$ has the property that every $s$-$t$ path through $u$ contains $X$;
3. some node $v$ has $X$ contained in the concatenation of the sequences of $s$-$v$ and $v$-$t$ cutnodes.

## Expansion

If every path through $u$ contains $X$, then any path cover, which must cover $u$, contains such a path, so $X$ is safe. Every $s$-$t$ path through $v$ passes through all $s$-$v$ and $v$-$t$ cutnodes in order, which gives the third form.

## Sources

- Francisco Sena, Romeo Rizzi and Alexandru I. Tomescu, "Safe Sequences via Dominators in DAGs for Path-Covering Problems", ESA 2025, LIPIcs 351, paper 55; preprint arXiv:2411.03871 (2024), Section 1, Theorem 1 (Characterization of safe sequences), <https://doi.org/10.48550/arXiv.2411.03871>.
