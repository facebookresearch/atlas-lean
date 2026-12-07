# Observability of CBNs via observed paths

This page describes observability of a conjunctive Boolean network through a decomposition of its dependency graph into chains of copy relations that end at measured nodes, like shift registers read at their last cell.

**Setting.** A *conjunctive Boolean network* (CBN) on state variables $X_1, \dots, X_n \in \{0,1\}$ updates synchronously by

$$
X_i(k+1) = \bigwedge_{j \in N_{\mathrm{in}}(X_i)} X_j(k),
$$

where the *dependency graph* $G$ is the directed graph on the nodes $X_1, \dots, X_n$ with an edge from $X_j$ to $X_i$ when $X_j(k)$ is an argument of the update of $X_i$, and $N_{\mathrm{in}}(X_i)$ is the set of in-neighbours of $X_i$ in $G$. Every node is assumed to have at least one in-neighbour, $N_{\mathrm{in}}(X_i) \ne \emptyset$, so that no update function is constant. A set of nodes is measured directly (the *directly observable* nodes, the sensors), giving outputs $y(k)$, the values of these nodes at time $k$. The CBN is *observable* if the initial state $X(0) = (X_1(0), \dots, X_n(0))$ is uniquely determined by the outputs $y(0), y(1), \dots$.

**Theorem.** A CBN is observable if and only if its dependency graph can be partitioned into disjoint *observed paths*: ordered node sets ending at a directly observable node in which every earlier node is not directly observable and is the unique in-neighbour of the next node (shift registers read at their last cell).

## Proof sketch

If $X_j$ has the single in-neighbour $X_i$, then $X_j(k+1) = X_i(k)$, so observing $X_j$ one step later reveals $X_i$. Chains of such copy relations propagate information backwards from sensors along observed paths, so the outputs of each path at successive times are the initial values of its nodes in reverse order.

## Related topics

- [Gene regulatory network dynamics](../../../gene-regulatory-network-dynamics/README.md)

## Sources

- Eyal Weiss and Michael Margaliot, "A Polynomial-Time Algorithm for Solving the Minimal Observability Problem in Conjunctive Boolean Networks", *IEEE Transactions on Automatic Control* 64 (2019), 2727–2736, <https://doi.org/10.1109/tac.2018.2882154>. Preprint version: arXiv:1706.04072 (2017), Corollary 1 with Proposition 1 (Section III-A), <https://doi.org/10.48550/arXiv.1706.04072>.
