# Exact closure under dynamical partitioning

This page is about SIR epidemics on a directed network. It asks when the joint probability of the states of three disjoint node sets can be written exactly through the probabilities of smaller sets, as needed to close the hierarchy of moment equations without approximation.

**Model.** Let $D = (V, A)$ be a directed graph on $N$ nodes. An infectious node $j$ makes infectious contacts to node $i$ by a Poisson process of rate $T_{ij} \ge 0$, with $T_{ij} > 0$ iff $(j,i) \in A$ and $T_{ii} = 0$; a susceptible node receiving a contact becomes infectious, and node $i$ recovers after an exponential time with rate $\gamma_i$ (recovered is absorbing). Initial node states are statistically independent. Angle brackets denote expectation, so the expectation $\langle \cdot \rangle$ of an indicator is the probability of its event.

**Notation.** For a set $W \subseteq V$, a state on $W$ is a map that gives each node of $W$ one of the states $S$ (susceptible), $I$ (infectious) or $R$ (recovered). For disjoint non-empty sets $X, Y, Z \subseteq V$ and a state $A$ on $X$, a state $B$ on $Y$ and a state $C$ on $Z$: $\psi^A_X$ is the indicator that every node of $X$ is in the state that $A$ gives it, $\psi^B_Y$ is the indicator that every node of $Y$ is in the state that $B$ gives it, and $\psi^C_Z$ is the indicator that every node of $Z$ is in the state that $C$ gives it. In each symbol the superscript names the state and the subscript names the node set. We write $C_i$ for the state that $C$ gives node $i \in Z$, so every node of $Z$ is susceptible in the state $C$ when $C_i = S$ for all $i \in Z$. A product of indicators is the indicator that all their events hold.

**Dynamical partitioning.** For $X \subseteq V$ let $\mathrm{IN}(X)$ be the set of nodes that can reach some member of $X$ by a directed path (so $X \subseteq \mathrm{IN}(X)$). For a set $Z$, $D - Z$ is the subgraph of $D$ on the nodes $V \setminus Z$. Disjoint non-empty $X, Y, Z \subseteq V$ are such that $Z$ is *dynamically partitioning* for $X$ and $Y$ if $\mathrm{IN}(X) \cap \mathrm{IN}(Y) = \varnothing$ in the subgraph $D - Z$ (for undirected networks: $Z$ separates $X$ from $Y$).

**Theorem.** If $Z$ is dynamically partitioning for $X$ and $Y$, every node of $Z$ is susceptible in the state $C$, and $\langle \psi^C_Z\rangle \ne 0$, then for all states $A$ on $X$ and $B$ on $Y$ and all times,
$$ \langle \psi^A_X \psi^B_Y \psi^C_Z \rangle = \frac{\langle \psi^A_X \psi^C_Z\rangle\,\langle \psi^B_Y \psi^C_Z\rangle}{\langle \psi^C_Z\rangle}. $$

## Expansion

If all nodes of $Z$ are susceptible, infection has not passed through $Z$, and since no node outside $Z$ can reach both $X$ and $Y$, the states of $X$ and $Y$ are driven by disjoint sets of independent Poisson processes, recovery clocks and initial states; hence they are conditionally independent given $\psi^C_Z$, which is the exact closure theorem.

## Sources

- Kieran J. Sharkey, Robert R. Wilkinson, "Complete hierarchies of SIR models on arbitrary networks with exact and approximate moment closure", arXiv:1501.06353 (2015), Section 3.1, Theorem 3.1. <https://doi.org/10.48550/arXiv.1501.06353>. Published version: Mathematical Biosciences 264 (2015), 74–85, <https://doi.org/10.1016/j.mbs.2015.03.008>; locators above refer to the arXiv version.
