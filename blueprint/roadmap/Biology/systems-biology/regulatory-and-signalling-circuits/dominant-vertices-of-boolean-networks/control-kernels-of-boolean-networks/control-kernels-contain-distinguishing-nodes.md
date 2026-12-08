# Control kernels contain distinguishing nodes

This page is about static control of a synchronous Boolean network toward one of its attractors. It asks what a control kernel must contain so that the pinning rules out every other attractor that the network had before control.

A synchronous Boolean network on $n$ nodes updates $x_i(t+1) = f_i(x_1(t), \dots, x_n(t))$ with $f_i : \{0,1\}^n \to \{0,1\}$. Here $x_i(t) \in \{0,1\}$ is the state of node $i$ at time $t$, and a state of the network is a vector in the configuration space $\{0,1\}^n$. Every trajectory ends in an **attractor** (fixed point or cycle), and its **basin** is the set of states converging to it. **Pinning** a node $j$ to a value $b$ replaces $f_j$ by the constant $b$, giving a network on the remaining $n - 1$ free nodes. The network's *original attractors* are its attractors before any pinning.

For an attractor $A$, a *control kernel* (CK) is a set of nodes of minimal size whose pinning to their values in $A$ makes the basin of $A$ the whole configuration space.

For a family $\mathcal A = \{A_1, \dots, A_r\} \subseteq \{0,1\}^n$ of $r$ distinct vectors, a set $W_i \subseteq \{1, \dots, n\}$ of coordinates is a *witness set* for $A_i$ if every $A_j \ne A_i$ in $\mathcal A$ differs from $A_i$ in some coordinate of $W_i$. A set of *distinguishing nodes* of $A$ is a set of nodes for which a pinning exists that is compatible with $A$ and incompatible with every other original attractor of the network. For fixed-point attractors, a set of distinguishing nodes of $A$ is a witness set for $A$ within the original attractors (nodes varying along a cycle count as differing from every constant value).

**Proposition.** Every CK of $A$ contains a set of distinguishing nodes of $A$ with respect to the network's original attractors.

## Expansion

Pinning node $j$ to $b$ deletes the $2^{n-1}$ states with $x_j = \bar b$, where $\bar b = 1 - b$ is the opposite value. An attractor is removed exactly when it uses such a state, so removing every competitor of $A$ requires a witness set.

## Sources

- E. Borriello, B. C. Daniels, "The basis of easy controllability in Boolean networks", Nature Communications 12 (2021) 5227, Proposition 2, <https://doi.org/10.1038/s41467-021-25533-3>, PMCID PMC8410781.
