# Reporting all node-safe walks in O(m^2 + n^3) time

This page is about the running time of an algorithm that reports every node-safe walk of a strongly connected directed graph. A node-safe walk is a walk that is a subwalk of some circular walk in every collection of circular walks that together cover all nodes.

Let $G$ be a strongly connected directed graph with $n$ nodes and $m$ edges. A **node-covering metagenomic reconstruction** of $G$ is a collection $\mathcal R$ of circular walks in $G$ such that every node lies on some walk in $\mathcal R$. A walk $w$ is **node-safe** if for every such $\mathcal R$ some $C \in \mathcal R$ contains $w$ as a subwalk.

**Theorem.** In a strongly connected graph $G$, all node-safe walks can be reported in $O(m^2 + n^3)$ time for $n$ nodes and $m$ edges (Obscura Acosta, Mäkinen and Tomescu 2018, Theorem 12).

## Depends on

None.

## Proof depends on

- [Omnitig](../omnitigs-and-safe-walks-in-genome-assembly/is-omnitig.md)
- [Node-safe walks are certified node-omnitigs](node-safe-walks-are-certified-node-omnitigs.md)
- [Certificates of a proper node-omnitig](certificates-of-a-proper-node-omnitig.md)

## Expansion

The algorithm builds one node-covering circular walk $C$ of length at most $n^2$, then extends safe windows $C(i,k)$ incrementally, testing the omnitig and certificate conditions. Here $C(i,k)$ is the subwalk of $C$ of length $k$ that starts at the $i$-th node of $C$.

## Sources

- N. Obscura Acosta, V. Mäkinen and A. I. Tomescu, *A safe and complete algorithm for metagenomic assembly*, Algorithms for Molecular Biology 13 (2018), 3, Theorem 12. <https://doi.org/10.1186/s13015-018-0122-7> (PMCID: PMC5802251)
