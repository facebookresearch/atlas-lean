# Diagonals force many unsigned min-sets

This page looks at input sets that contain a point far, in Hamming distance, from all the other inputs. It asks what such a point means for the number of unsigned wiring diagrams that the data can leave possible for a discrete network node.

**Setting.** A discrete network node is modelled by an unknown function $f : \{0,\dots,p-1\}^n \to \{0,\dots,p-1\}$ of the variables $x_1,\dots,x_n$ (Boolean when $p = 2$). Data $\mathcal{D}$ consist of an input set $V \subseteq \{0,\dots,p-1\}^n$ and an output assignment $T : V \to \{0,\dots,p-1\}$. The support of a function is the set of variables on which it depends. A set $Y$ of variables is *feasible* if some function of only those variables fits the data. That is, some $g$ with $g(s) = T(s)$ for all $s \in V$ has its support contained in $Y$. An *unsigned min-set* is a minimal feasible set (the unsigned wiring diagram).

**Definitions.** $V$ has a *diagonal of length $l$* if $V$ has at least two points and some point $q \in V$ (the diagonal point) differs from every other point of $V$ in at least $l \ge 2$ coordinates. Equivalently, the smallest number of coordinates in which $q$ differs from another point of $V$ is at least $l$.

**Theorem.** If $V$ has a diagonal of length $l$, some output assignment has at least $l$ unsigned min-sets.

## Expansion

A diagonal point is isolated from the rest of $V$ by $l$ coordinate changes at once, so attributing its different output to any one of those $l$ coordinates gives $l$ distinct minimal explanations.

## Sources

- A. Veliz-Cuba, V. Newsome-Slade, E. S. Dimitrova, "A unified approach to reverse engineering and data selection for unique network identification", *SIAM Journal on Applied Dynamical Systems* 23(1) (2024), 592–615, Theorem thm:diag_unsigned, <https://doi.org/10.1137/22m1540570> (preprint arXiv:2212.05348).
