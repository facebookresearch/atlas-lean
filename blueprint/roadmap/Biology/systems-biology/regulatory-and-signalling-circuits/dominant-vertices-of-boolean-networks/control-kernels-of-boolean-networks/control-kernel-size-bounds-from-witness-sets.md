# Control kernel size bounds from witness sets

This page is about the size of a control kernel of an attractor of a synchronous Boolean network. It asks how that size compares with the number of input nodes and the sizes of minimal witness sets found in successive rounds of pinning.

A synchronous Boolean network on $n$ nodes updates $x_i(t+1) = f_i(x_1(t), \dots, x_n(t))$ with $f_i : \{0,1\}^n \to \{0,1\}$. Here $x_i(t) \in \{0,1\}$ is the state of node $i$ at time $t$, and a state of the network is a vector in the configuration space $\{0,1\}^n$. Every trajectory ends in an **attractor** (fixed point or cycle), and its **basin** is the set of states converging to it. **Pinning** a node $j$ to a value $b$ replaces $f_j$ by the constant $b$, giving a network on the remaining $n - 1$ free nodes. The network's *original attractors* are its attractors before any pinning.

For an attractor $A$, a *control kernel* (CK) is a set of nodes of minimal size whose pinning to their values in $A$ makes the basin of $A$ the whole configuration space, and $|\mathrm{CK}|$ is its number of nodes. A node $p$ is an *input node* if its update rule is the identity, $f_p(x) = x_p$.

For a family $\mathcal A = \{A_1, \dots, A_r\} \subseteq \{0,1\}^n$ of $r$ distinct vectors, a set $W_i \subseteq \{1, \dots, n\}$ of coordinates is a *witness set* for $A_i$ if every $A_j \ne A_i$ in $\mathcal A$ differs from $A_i$ in some coordinate of $W_i$. Nodes varying along a cycle count as differing from every constant value. A witness set is *minimal* if no witness set for $A_i$ has fewer coordinates.

**Theorem.** Let $m$ be the number of input nodes and, after pinning them to their values in $A$, let $w^{(1)}$ be a minimal witness set for $A$ against the remaining original attractors and $w^{(i)}$, $i \ge 2$, minimal witness sets against the attractors newly created by successive rounds of pinning. Then
$$m + |w^{(1)}| \;\le\; |\mathrm{CK}| \;\le\; m + |w^{(1)}| + \sum_{i \ge 2} |w^{(i)}| .$$

## Expansion

Pinning can also create attractors (a state agreeing with its image except in the pinned coordinate becomes a fixed point), whence the upper bound. Pinning an input node never creates one. A random-transition heuristic predicts about one new fixed point per round, so the first-order approximation $m + |w^{(1)}|$ dominates. Since revealing one bit roughly halves the candidate attractors, average minimal witness sets tend to scale like $\log_2 r$, with $r$ the number of attractors. This matches the empirical $\langle|\mathrm{CK}|\rangle \approx \log_2 r$ across curated cell-regulatory networks, though exceptions to $\log_2 r$ as an upper bound for witness sets exist (finite projective planes).

## Sources

- E. Borriello, B. C. Daniels, "The basis of easy controllability in Boolean networks", Nature Communications 12 (2021) 5227, Eq. 2, <https://doi.org/10.1038/s41467-021-25533-3>, PMCID PMC8410781.
