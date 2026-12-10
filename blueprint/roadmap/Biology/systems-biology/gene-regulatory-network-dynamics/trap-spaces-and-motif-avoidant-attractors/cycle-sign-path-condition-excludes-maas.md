# Cycle-sign path condition excludes MAAs

This page concerns how the signed cycles of the interaction graph of an asynchronous Boolean network are linked by paths, and asks when that arrangement leaves no room for a motif-avoidant attractor (MAA).

Let $f = (f_1, \dots, f_N) : \{0,1\}^N \to \{0,1\}^N$ be a Boolean network. Under **asynchronous update**, the state transition graph (STG) has an edge from $x$ to the state obtained by replacing $x_i$ by $f_i(x)$, for each $i$ with $f_i(x) \ne x_i$. An **attractor** is a terminal strongly connected component of the STG (a minimal trap set).

A **subspace** is a subcube $\{x : x_i = c_i \text{ for } i \in I\}$ with some coordinates fixed and the rest free. A **trap space** is a subspace that no transition leaves; a **minimal trap space** contains no smaller trap space. An attractor contained in no minimal trap space is **motif-avoidant** (MAA).

The **interaction graph** of $f$ has the variables $1, \dots, N$ as nodes and an edge from $j$ to $i$ when $f_i$ depends on $x_j$. Each edge has a sign: $+1$ for an activation, $-1$ for an inhibition, and $0$ for a dual influence, which activates or inhibits depending on context. The sign of a cycle is the product of the signs of its edges. A cycle is **non-positive** if its sign is $-1$ or $0$, and **non-negative** if its sign is $+1$ or $0$. A path from one cycle to another is a directed path from a node of the first cycle to a node of the second.

**Theorem.** MAAs are impossible when the interaction graph has no path from a non-positive cycle to a non-negative cycle (cycle signs being products of edge signs $+1$, $-1$, $0$).

## Sources

- S. Pastva, K. H. Park, O. Huvar, J. C. Rozum, R. Albert, "An open problem: Why are motif-avoidant attractors so rare in asynchronous Boolean networks?", *Journal of Mathematical Biology* (2025), summary of prior results on signed cycles (citing Richard and Tonello 2023), <https://doi.org/10.1007/s00285-025-02235-8> (PMC12162798).
