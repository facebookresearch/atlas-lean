# Pseudo tree of single-source $k$-shortest simple paths

**Setting.** $G = (V, E)$ is a directed graph with $n$ nodes, $m$ edges and nonnegative edge lengths $d$ (for gene networks, e.g. $-\log$ of interaction confidence), with source gene $S$, and $k \ge 1$ is an integer. For each node $A \ne S$, the *top-$k$ shortest paths* are the $k$ shortest simple paths from $S$ to $A$ (all of them when fewer than $k$ exist). Assume that distinct simple paths from $S$ to the same node have distinct lengths, so that the top-$k$ sets are well defined.

**Definitions.** A **pseudo tree** stores all top-$k$ shortest paths from $S$ to every node as root-to-node paths (**tree-paths**) of a rooted tree, obtained from the shortest-path tree ($k = 1$) by merging the 2nd to $k$-th shortest paths into it along their longest common prefixes. A tree node other than the root is a **path node** if its tree-path is a top-$k$ shortest path to its graph node, and a **dummy node** otherwise (a prefix of a top-$k$ path to a farther node need not itself be top-$k$).

**Theorem.**

1. *(Dummy-node structure.)* If a top-$k$ shortest path $P$ from $S$ to $A$ passes through a dummy node $B$, with suffix $P_{BA}$ from $B$ to $A$, then every top-$k$ shortest path $P_{SB}$ from $S$ to $B$ either meets $P_{BA}$ at a node other than $B$, or is the prefix of some top-$k$ shortest path from $S$ to $A$.
2. *(Size.)* If every node other than $S$ has at least $k$ simple paths from $S$, the pseudo tree has exactly $(n-1)k$ path nodes. It has $O(n^2 k)$ nodes in total, and for each fixed $k \ge 2$ this order is attained by some graphs. For $k = 1$ the pseudo tree is the shortest-path tree; if every node is reachable from $S$, it has exactly $n$ nodes.
3. *(Path-node construction.)* Growing the tree Dijkstra-style, repeatedly adding the cheapest extension $S \Rightarrow N'_a \to N'_b$ that keeps the tree-path simple and gives $N_b$ fewer than $k$ copies, with tree height capped at $h$, runs in $O\big(nk\log(nk) + mk(h + k)\big)$ time with a Fibonacci-heap priority queue, versus $O\big(nhk(m + n\log n)\big)$ for $n - 1$ runs of Yen's single-pair algorithm.

## Expansion

Shih and Parthasarathy's heuristic in item 3 keeps only path nodes, as dummies are rare in real interaction networks, and their diversity step then re-ranks near-duplicate paths so that the reported pathways cover different functions.

## Sources

- Y.-K. Shih and S. Parthasarathy, "A single source k-shortest paths algorithm to infer regulatory pathways in a gene network", Bioinformatics 28 (2012), i49–i58, Section 4.2 (Definitions 1–3, Theorems 1–3, Algorithm 1), <https://doi.org/10.1093/bioinformatics/bts212>, PMCID: PMC3371844.
- J. Y. Yen, "Finding the k shortest loopless paths in a network", Management Science 17 (1971), 712–716.
