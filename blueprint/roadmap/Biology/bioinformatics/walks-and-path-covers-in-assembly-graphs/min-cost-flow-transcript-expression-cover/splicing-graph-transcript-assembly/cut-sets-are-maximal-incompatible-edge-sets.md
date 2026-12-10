# Cut sets are maximal incompatible edge sets

This page is about the edges of a splicing graph that cross the gap between two consecutive positions of a topological order. It asks how these edge sets relate to the sets of edges that no single directed path can contain together.

Let $G = (V, E)$ be a splicing graph: a finite directed acyclic graph with an added source $s$ and sink $t$, such that every vertex lies on some $s$–$t$ path. Fix a topological order $v_1 = s, v_2, \dots, v_{|V|} = t$. Two edges are **compatible** if some directed path contains both, and **incompatible** otherwise. For $1 \le i < |V|$ let $I_i = \{(v_a, v_b) \in E : a \le i < b\}$ be the edges crossing the gap between positions $i$ and $i + 1$.

**Theorem.** For every $1 \le i < |V|$, the edges of $I_i$ are pairwise incompatible, and every edge $e \notin I_i$ is compatible with some edge of $I_i$; so $I_i$ is a maximal set of pairwise incompatible edges.

## Expansion

Pairwise incompatibility: a directed path visits vertices in increasing topological position, so it crosses the gap between positions $i$ and $i + 1$ at most once and contains at most one edge of $I_i$. Maximality: if $e = (v_a, v_b) \notin I_i$ then either $b \le i$ or $a > i$. In the first case $v_b$ lies on a path to $t$, which must cross the gap by some edge $f \in I_i$, and $e$ followed by that path contains both $e$ and $f$; the case $a > i$ is symmetric using a path from $s$ to $v_a$.

## Sources

- J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen, X. Huang, "BinPacker: packing-based de novo transcriptome assembly from RNA-seq data", PLoS Computational Biology 12 (2016) e1004772, Methods, Section 2 ("Topological ordering of splicing graph and detecting a maximal set of pairwise incompatible edges") and Theorem 1 in S1 Text, <https://doi.org/10.1371/journal.pcbi.1004772> (PMC4760927).
