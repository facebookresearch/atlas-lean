# Harary balance criterion for species graphs

This page concerns the signed species graph of a system of differential equations. It asks when the graph admits a spin assignment that makes every edge consistent, and how many such assignments a connected graph has.

**Species graph.** For a system $\dot x = f(x)$ of $n$ species, the species graph $G$ has one node $v_i$ per species and an edge $v_j \to v_i$ ($j \neq i$) whenever $\partial f_i / \partial x_j$ is not identically zero, labeled $+1$ if $\partial f_i/\partial x_j \ge 0$ everywhere and $-1$ if $\partial f_i/\partial x_j \le 0$ everywhere. Here $x = (x_1, \dots, x_n)$ is the vector of species concentrations and $f_i$, the $i$-th component of $f$, is the rate of change of species $i$. Self-loops (diagonal Jacobian entries) are omitted for differential equations; a sign-changing entry is split into an activating and an inhibiting path through an added intermediate node, so $G$ has no multiple edges. An edge labeled $-1$ is a negative edge.

**Consistency.** A spin assignment is a map $\sigma : \{v_1, \dots, v_n\} \to \{+1, -1\}$, with $\sigma_i = \sigma(v_i)$. An edge $v_j \to v_i$ with label $J_{ij}$ is consistent with $\sigma$ if $J_{ij}\, \sigma_i \sigma_j = +1$: positive edges join equal spins and negative edges join opposite spins. A spin assignment is consistent if every edge of $G$ is consistent with it. The spin flip of $\sigma$ is the assignment $-\sigma$, which reverses every spin.

**Loops and paths.** An undirected path or loop of $G$ is a sequence of edges in which each edge may be traversed forward or backward; a loop starts and ends at the same node. The sign of a path is the product of the labels of its edges. $G$ is connected if any two nodes are joined by an undirected path.

**Theorem (balance criterion).** $G$ admits a consistent spin assignment if and only if every undirected loop of $G$ (edges may be traversed backward) carries an even number, possibly zero, of negative edges; equivalently, any two undirected paths between the same two nodes have the same sign. If $G$ is connected, there are then exactly two consistent assignments, each the spin flip of the other.

## Expansion

If $\sigma$ is consistent, multiply $J_{ij} = \sigma_i \sigma_j$ around any undirected loop: each spin appears twice, so the product of the edge signs is $+1$. Conversely, on a connected balanced graph, fix $\sigma(v_1) = +1$ and give every other node the sign of any path from $v_1$; path independence makes this well defined and every edge consistent. The only freedom is the choice at $v_1$, hence two assignments. Balance can be checked by a linear-time traversal, so testing monotonicity never requires trying all $2^n$ assignments.

## Sources

- E. D. Sontag, "Monotone and near-monotone biochemical networks", Systems and Synthetic Biology 1 (2007) 59 to 87, section "Spin assignments and consistency" (balance criterion, quoting Theorem 3 of Harary 1953), <https://doi.org/10.1007/s11693-007-9005-9>, PMCID PMC2533521.
