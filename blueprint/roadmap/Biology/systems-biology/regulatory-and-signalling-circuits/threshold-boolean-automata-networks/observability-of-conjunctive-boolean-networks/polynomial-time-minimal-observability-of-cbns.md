# Polynomial-time minimal observability of CBNs

This page concerns the minimal observability problem for conjunctive Boolean networks: how few extra nodes must be measured so that the initial state can be reconstructed, and whether this can be computed efficiently.

**Setting.** A *conjunctive Boolean network* (CBN) on state variables $X_1, \dots, X_n \in \{0,1\}$ updates synchronously by

$$
X_i(k+1) = \bigwedge_{j \in N_{\mathrm{in}}(X_i)} X_j(k),
$$

where the *dependency graph* $G$ is the directed graph on the nodes $X_1, \dots, X_n$ with an edge from $X_j$ to $X_i$ when $X_j(k)$ is an argument of the update of $X_i$, and $N_{\mathrm{in}}(X_i)$ is the set of in-neighbours of $X_i$ in $G$. Every node is assumed to have at least one in-neighbour, $N_{\mathrm{in}}(X_i) \ne \emptyset$, so that no update function is constant. A set of nodes is measured directly (the *directly observable* nodes, the sensors), giving outputs $y(k)$, the values of these nodes at time $k$. The CBN is *observable* if the initial state $X(0) = (X_1(0), \dots, X_n(0))$ is uniquely determined by the outputs $y(0), y(1), \dots$. An algorithm is *polynomial-time* if its running time is bounded by a polynomial in the number $n$ of state variables.

**Theorem.** *(Minimal observability.)* The problem of choosing a minimum number of additional directly observable nodes that makes a given CBN observable is solved exactly by a polynomial-time algorithm.

## Proof sketch

Since testing observability of general Boolean networks is NP-hard, the conjunctive structure is what makes the polynomial-time sensor placement possible.

## Related topics

- [Gene regulatory network dynamics](../../../gene-regulatory-network-dynamics/README.md)

## Sources

- Eyal Weiss and Michael Margaliot, "A Polynomial-Time Algorithm for Solving the Minimal Observability Problem in Conjunctive Boolean Networks", *IEEE Transactions on Automatic Control* 64 (2019), 2727–2736, <https://doi.org/10.1109/tac.2018.2882154>. Preprint version: arXiv:1706.04072 (2017), Theorem 2 and the complexity analysis of Algorithm 2 (Section III-B), <https://doi.org/10.48550/arXiv.1706.04072>.
