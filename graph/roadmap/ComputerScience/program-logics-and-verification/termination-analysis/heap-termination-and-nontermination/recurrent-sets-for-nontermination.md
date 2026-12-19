# Recurrent sets for non-termination

An *open recurrent set* for a transition system $(S, I, R)$ is a nonempty subset of states $G \subseteq S$ intersecting $I$ from which every state has at least one $R$-successor in $G$; a *closed recurrent set* strengthens this by requiring every enabled $R$-successor of every state in $G$ to remain inside $G$.

Formally, given a transition system with state space $S$, initial states $I \subseteq S$, and transition relation $R \subseteq S \times S$:

- $G \subseteq S$ is an **open recurrent set** if $G \cap I \neq \emptyset$ and

$$\forall s \in G,\; \exists s' \in G,\; (s, s') \in R.$$

- $G \subseteq S$ is a **closed recurrent set** if $G \cap I \neq \emptyset$, every $s \in G$ has at least one $R$-successor ($\forall s \in G,\; \exists s' \in S,\; (s, s') \in R$), and $G$ is positively invariant under $R$:

$$\forall s \in G,\; \forall s' \in S,\; (s, s') \in R \implies s' \in G.$$

By dependent choice, a transition system admits an infinite execution starting from $I$ if and only if it possesses an open recurrent set; for deterministic transition systems, open and closed recurrent sets coincide.

## Depends on

- [Linear ranking functions](../ranking-functions-for-linear-loops/linear-ranking-functions.md)

## Proof depends on

None.

## Sources

- A. Gupta, T. A. Henzinger, R. Majumdar, A. Rybalchenko and R.-G. Xu, "Proving Non-Termination", *Proceedings of POPL 2008*, ACM, 2008, pp. 147–158, [DOI 10.1145/1328438.1328459](https://doi.org/10.1145/1328438.1328459), Section 3, Definition 1 and Theorem 1.
- J. Leike and M. Heizmann, "Geometric Nontermination Arguments", *Proceedings of TACAS 2018*, LNCS 10806, Springer, 2018, pp. 266–283, [DOI 10.1007/978-3-319-89963-3_16](https://doi.org/10.1007/978-3-319-89963-3_16), Section 2.
