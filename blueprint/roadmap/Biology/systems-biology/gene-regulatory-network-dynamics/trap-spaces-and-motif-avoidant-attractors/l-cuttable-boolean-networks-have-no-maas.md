# L-cuttable Boolean networks have no MAAs

This page concerns asynchronous Boolean networks whose interaction graph is cut by linear nodes, and asks whether such networks can carry a motif-avoidant attractor (MAA).

Let $f = (f_1, \dots, f_N) : \{0,1\}^N \to \{0,1\}^N$ be a Boolean network. Under **asynchronous update**, the state transition graph (STG) has an edge from $x$ to the state obtained by replacing $x_i$ by $f_i(x)$, for each $i$ with $f_i(x) \ne x_i$. An **attractor** is a terminal strongly connected component of the STG (a minimal trap set).

A **subspace** is a subcube $\{x : x_i = c_i \text{ for } i \in I\}$ with some coordinates fixed and the rest free. A **trap space** is a subspace that no transition leaves; a **minimal trap space** contains no smaller trap space. An attractor contained in no minimal trap space is **motif-avoidant** (MAA).

The **interaction graph** of $f$ has the variables $1, \dots, N$ as nodes and an edge from $j$ to $i$ when $f_i$ depends on $x_j$; an edge from $i$ to itself is a self-loop. The **regulators** of a node are the nodes with an edge into it, and its **targets** are the nodes it has an edge to. The in-degree of a node is its number of regulators, and its out-degree is its number of targets.

**Theorem.** MAAs are impossible when the interaction graph is L-cuttable: a linear node (in-degree and out-degree one) occurs in every cycle, self-loops included, and on every path from a node with several targets to a node with several regulators.

## Sources

- S. Pastva, K. H. Park, O. Huvar, J. C. Rozum, R. Albert, "An open problem: Why are motif-avoidant attractors so rare in asynchronous Boolean networks?", *Journal of Mathematical Biology* (2025), section "Random Boolean network ensembles" (citing Naldi, Richard and Tonello 2023), <https://doi.org/10.1007/s00285-025-02235-8> (PMC12162798).
