# Largest state in M_E has transmission-block size

This page concerns the exact closed system of moment equations for Markovian SIR epidemics on a directed network, built with exact closures. It asks which feature of the network sets the size of the largest subsystem that this exact system needs.

**Model.** Let $D = (V, A)$ be a directed graph on $N$ nodes. An infectious node $j$ makes infectious contacts to node $i$ by a Poisson process of rate $T_{ij} \ge 0$, with $T_{ij} > 0$ iff $(j,i) \in A$ and $T_{ii} = 0$; a susceptible node receiving a contact becomes infectious, and node $i$ recovers after an exponential time with rate $\gamma_i$ (recovered is absorbing). Initial node states are statistically independent. $S_i, I_i$ denote the indicators of node $i$ being susceptible or infectious, and angle brackets denote expectation.

**Subsystem states.** A subsystem state is a state $A$ on a set $W \subseteq V$ that gives every node of $W$ the state $S$ or $I$; $\psi^A_W$ is the indicator that every node of $W$ is in the state that $A$ gives it, and the number of nodes of the state is $|W|$.

**Dynamical partitioning.** For $X \subseteq V$ let $\mathrm{IN}(X)$ be the set of nodes that can reach some member of $X$ by a directed path. For disjoint non-empty $X, Y, Z \subseteq V$, $Z$ is *dynamically partitioning* for $X$ and $Y$ if $\mathrm{IN}(X) \cap \mathrm{IN}(Y) = \varnothing$ in the subgraph $D - Z$ of $D$ on the nodes $V \setminus Z$.

**The set $M_E$.** By the master equation, $\frac{d}{dt}\langle \psi^A_W\rangle$ is a combination of probabilities of states on $W$ and of terms $\langle \phi\, I_n\rangle$, where $n \notin W$ has an arc to a node $k \in W$ and $\phi$ is the indicator of a state on $W$ in which $k$ is susceptible. Whenever $\{k\}$ is dynamically partitioning for $\{n\}$ and $W \setminus \{k\}$, such a term is replaced by the exact closure $\langle \phi\rangle\langle S_kI_n\rangle/\langle S_k\rangle$; otherwise it is kept, which brings a state on $W \cup \{n\}$ into the system. Applying these exact rate equations repeatedly to all singletons $S_i$, $I_i$ ($i \in V$) and to every new subsystem state that emerges gives a finite closed set $M_E$ of subsystem states.

**Transmission blocks.** For $W \subseteq V$, $D[W]$ is the subgraph of $D$ on the nodes of $W$ with the arcs that have both endpoints in $W$; its underlying graph replaces each arc by an undirected edge. Call $D[W]$ a *directed sub-block* if its underlying graph is biconnected and some node of $W$ is reachable from all others within $D[W]$, and a *transmission block* if it is a maximal directed sub-block, that is, no $U \supset W$ makes $D[U]$ a directed sub-block. The size of a transmission block $D[W]$ is $|W|$.

**Theorem.** If $D$ has at least one arc, the largest member of $M_E$ has as many nodes as the largest transmission block, or $2$ nodes if there is no transmission block.

## Expansion

In general the closure fails only inside biconnected regions from which infection can reach a common node, which is what the transmission-block bound captures; for undirected graphs transmission blocks are the ordinary blocks, so the exact system needs subsystems no larger than the largest biconnected component.

## Sources

- Kieran J. Sharkey, Robert R. Wilkinson, "Complete hierarchies of SIR models on arbitrary networks with exact and approximate moment closure", arXiv:1501.06353 (2015), Section 3.3, Theorem 3.3. <https://doi.org/10.48550/arXiv.1501.06353>. Published version: Mathematical Biosciences 264 (2015), 74–85, <https://doi.org/10.1016/j.mbs.2015.03.008>; locators above refer to the arXiv version.
