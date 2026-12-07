# Diagonals force multiple unsigned min-sets

This page asks how an input set of a discrete network node can fail to identify the unsigned wiring diagram. It looks at a point of the input set that lies far, in Hamming distance, from all other inputs, and asks how many minimal wiring diagrams some outputs can then allow.

**Setting.** A discrete network node is modelled by an unknown function $f : \{0,\dots,p-1\}^n \to \{0,\dots,p-1\}$ (Boolean when $p = 2$). Data $\mathcal{D}$ consist of an input set $V \subseteq \{0,\dots,p-1\}^n$ and an output assignment $T : V \to \{0,\dots,p-1\}$. A set of variables $Y \subseteq \{x_1,\dots,x_n\}$ is *feasible* if some function of only those variables fits the data, that is, some $g$ with $g(s) = T(s)$ for all $s \in V$ depends on no variable outside $Y$. An *unsigned min-set* is a minimal feasible set (the unsigned wiring diagram).

**Definition.** $V$ has a *diagonal of length $l$* if some point $v \in V$ differs from every other point of $V$ in at least $l \ge 2$ coordinates, where $l$ is the largest such number.

**Theorem.** If $V$ has a diagonal of length $l$, some output assignment has at least $l$ unsigned min-sets.

## Expansion

A diagonal point is isolated from the rest of $V$ by $l$ coordinate changes at once, so attributing its different output to any one of those $l$ coordinates gives $l$ distinct minimal explanations.

## Sources

- A. Veliz-Cuba, V. Newsome-Slade, E. S. Dimitrova, "A unified approach to reverse engineering and data selection for unique network identification", *SIAM Journal on Applied Dynamical Systems* 23(1) (2024), 592–615, Theorem 4, <https://doi.org/10.1137/22m1540570> (preprint arXiv:2212.05348).
