# Certificates of a proper node-omnitig

This page relates the certificates of a walk in a directed graph to the certificates of the single nodes that the walk passes through. A certificate is a node whose cycles all contain the walk. The question is asked for walks that are proper node-omnitigs.

Let $G$ be a directed graph and let $w = (v_0, e_0, v_1, \dots, v_t, e_t, v_{t+1})$ be a walk in $G$, with nodes $v_0, \dots, v_{t+1}$ and edges $e_0, \dots, e_t$. The walk $w$ is a **node-omnitig** if (i) for all $1 \le i \le j \le t$ there is no proper $v_j$–$v_i$ path whose first edge differs from $e_j$ and whose last edge differs from $e_{i-1}$, and (ii) for every $0 \le j \le t$ the edge $e_j$ is the only $v_j$–$v_{j+1}$ path.

A node $x$ is a **certificate** of $w$ if $w$ is a subwalk of every cycle through $x$. The set of all certificates of $w$ is $\operatorname{Cert}(w)$. A single node $v_i$ is a walk with no edges, so $\operatorname{Cert}(v_i)$ is the set of nodes $x$ such that every cycle through $x$ passes through $v_i$. The symbol $\bigcap_{i=0}^{t+1} \operatorname{Cert}(v_i)$ denotes the intersection $\operatorname{Cert}(v_0) \cap \operatorname{Cert}(v_1) \cap \dots \cap \operatorname{Cert}(v_{t+1})$. It is the set of nodes $x$ that lie in $\operatorname{Cert}(v_i)$ for every index $i$ with $0 \le i \le t+1$.

**Lemma.** Let $w = (v_0, e_0, v_1, \dots, v_t, e_t, v_{t+1})$ be a walk in a graph $G$. For a proper node-omnitig, $\operatorname{Cert}(w) = \bigcap_{i=0}^{t+1} \operatorname{Cert}(v_i)$ (Obscura Acosta, Mäkinen and Tomescu 2018, Lemma 6). That is, when $w$ is a proper node-omnitig, the certificates of $w$ are exactly the nodes that are certificates of every node $v_0, \dots, v_{t+1}$ of $w$.

## Depends on

- [Omnitig](../omnitigs-and-safe-walks-in-genome-assembly/is-omnitig.md)

## Proof depends on

- [Omnitig](../omnitigs-and-safe-walks-in-genome-assembly/is-omnitig.md)

## Sources

- N. Obscura Acosta, V. Mäkinen and A. I. Tomescu, *A safe and complete algorithm for metagenomic assembly*, Algorithms for Molecular Biology 13 (2018), 3, Lemma 6. <https://doi.org/10.1186/s13015-018-0122-7> (PMCID: PMC5802251)
