# Observability of CBNs via properties O1 and O2

This page characterizes, in terms of the dependency graph alone, when the initial state of a conjunctive Boolean network can be reconstructed from the values of a chosen set of directly measured nodes.

**Setting.** A *conjunctive Boolean network* (CBN) on state variables $X_1, \dots, X_n \in \{0,1\}$ updates synchronously by

$$
X_i(k+1) = \bigwedge_{j \in N_{\mathrm{in}}(X_i)} X_j(k),
$$

where the *dependency graph* $G$ is the directed graph on the nodes $X_1, \dots, X_n$ with an edge from $X_j$ to $X_i$ when $X_j(k)$ is an argument of the update of $X_i$, and $N_{\mathrm{in}}(X_i)$ is the set of in-neighbours of $X_i$ in $G$. Every node is assumed to have at least one in-neighbour, $N_{\mathrm{in}}(X_i) \ne \emptyset$, so that no update function is constant. Written as a product, the update is $X_i(k+1) = \prod_{j=1}^n X_j(k)^{\epsilon_{ji}}$, where $\epsilon_{ji} = 1$ if $X_j \in N_{\mathrm{in}}(X_i)$ and $\epsilon_{ji} = 0$ otherwise. If all exponents of a node were $0$, its update would be the constant $1$, and the arguments for necessity, which compare with the all-zero initial state and use that this state stays zero, would fail. Without the hypothesis the theorem below fails: for $N_{\mathrm{in}}(X_a) = \{X_a\}$, $N_{\mathrm{in}}(X_s) = \emptyset$, $N_{\mathrm{in}}(X_o) = \{X_a, X_s\}$ and $N_{\mathrm{in}}(X_t) = \{X_s\}$, with $X_o$ and $X_t$ directly observable, $X_t(1) = X_s(0)$ and $X_o(2) = X_a(1) \wedge 1 = X_a(0)$, so the network is observable although $O_1$ fails at $X_a$. A set of nodes is measured directly (the *directly observable* nodes, the sensors), giving outputs $y(k)$, the values of these nodes at time $k$. The CBN is *observable* if the initial state $X(0) = (X_1(0), \dots, X_n(0))$ is uniquely determined by the outputs $y(0), y(1), \dots$. A *cycle* of $G$ is a closed walk along edges of $G$ whose nodes are distinct, except that it starts and ends at the same node.

**Properties.**
- *$O_1$:* every non-directly-observable node $X_i$ is the unique in-neighbour of some other node $X_j$, i.e. $N_{\mathrm{in}}(X_j) = \{X_i\}$.
- *$O_2$:* every cycle of $G$ consisting only of non-directly-observable nodes contains a node $X_i$ that is the unique in-neighbour of some node $X_j$ not on the cycle.

**Theorem.** A CBN is observable if and only if it satisfies $O_1$ and $O_2$.

## Proof sketch

If $X_j$ has the single in-neighbour $X_i$, then $X_j(k+1) = X_i(k)$, so observing $X_j$ one step later reveals $X_i$. Chains of such copy relations propagate information backwards from sensors. A node that is never the sole input of anything is masked by the AND with other inputs (a $0$ elsewhere hides its value), so it must be measured directly, which is property $O_1$. Cycles are the delicate case: a cycle of unmeasured nodes whose information only circulates inside the cycle can rotate its pattern without changing the outputs, unless some node exits the cycle as the sole input of an outside node, which is property $O_2$.

## Related topics

- [Gene regulatory network dynamics](../../../gene-regulatory-network-dynamics/README.md)

## Sources

- Eyal Weiss and Michael Margaliot, "A Polynomial-Time Algorithm for Solving the Minimal Observability Problem in Conjunctive Boolean Networks", *IEEE Transactions on Automatic Control* 64 (2019), 2727–2736, <https://doi.org/10.1109/tac.2018.2882154>. Preprint version: arXiv:1706.04072 (2017), Theorem 1 (Section III-A), <https://doi.org/10.48550/arXiv.1706.04072>.
