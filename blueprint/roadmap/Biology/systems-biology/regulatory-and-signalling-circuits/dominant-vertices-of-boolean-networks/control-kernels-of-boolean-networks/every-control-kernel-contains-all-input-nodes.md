# Every control kernel contains all input nodes

This page is about static control of a synchronous Boolean network toward one of its attractors. It asks how the input nodes, whose update rule keeps their own value, relate to a control kernel of that attractor.

A synchronous Boolean network on $n$ nodes updates $x_i(t+1) = f_i(x_1(t), \dots, x_n(t))$ with $f_i : \{0,1\}^n \to \{0,1\}$. Here $x_i(t) \in \{0,1\}$ is the state of node $i$ at time $t$, and a state of the network is a vector in the configuration space $\{0,1\}^n$. Every trajectory ends in an **attractor** (fixed point or cycle), and its **basin** is the set of states converging to it. **Pinning** a node $j$ to a value $b$ replaces $f_j$ by the constant $b$, giving a network on the remaining $n - 1$ free nodes.

For an attractor $A$, a *control kernel* (CK) is a set of nodes of minimal size whose pinning to their values in $A$ makes the basin of $A$ the whole configuration space. A node $p$ is an *input node* if its update rule is the identity, $f_p(x) = x_p$.

**Proposition.** Every CK contains all input nodes.

## Expansion

Unpinned input nodes keep both values viable forever, so no other pinning can select between the attractors they index.

## Sources

- E. Borriello, B. C. Daniels, "The basis of easy controllability in Boolean networks", Nature Communications 12 (2021) 5227, Proposition 1, <https://doi.org/10.1038/s41467-021-25533-3>, PMCID PMC8410781.
