# Corner diagonals force multiple signed min-sets

This page asks how an input set of a discrete network node, with any number of states, can fail to identify the signed wiring diagram. It looks at a corner point of the input set that lies far, in Hamming distance, from all other inputs, and asks how many signed minimal wiring diagrams some outputs can then allow.

**Setting.** A discrete network node is modelled by an unknown function $f : \{0,\dots,p-1\}^n \to \{0,\dots,p-1\}$. Data $\mathcal{D}$ consist of an input set $V \subseteq \{0,\dots,p-1\}^n$ and an output assignment $T : V \to \{0,\dots,p-1\}$. A function is *unate* if each variable $x_i$ either does not affect it, or acts as an *activator* (raising $x_i$ never lowers the output), or acts as an *inhibitor* (raising $x_i$ never raises the output). Its *signed support* is the set of literals $x_i$ for its activators and $\overline{x_i}$ for its inhibitors. A set $Y$ of literals from $\{x_1,\dots,x_n,\overline{x_1},\dots,\overline{x_n}\}$ is *feasible* if some unate function $g$ with $g(s) = T(s)$ for all $s \in V$ has signed support inside $Y$. A *signed min-set* is a minimal feasible set of literals: a wiring diagram that additionally records whether each variable acts as an activator or inhibitor.

**Definitions.** $V$ has a *diagonal of length $l$* if some point $v \in V$, the *diagonal point*, differs from every other point of $V$ in at least $l \ge 2$ coordinates, where $l$ is the largest such number. A point is a *corner* if each of its coordinates is $0$ or $p-1$, the smallest or the largest value a variable can take.

**Theorem.** Suppose $V$ has a diagonal of length $l$. Then, when the diagonal point is a corner, some output assignment has at least $l$ signed min-sets.

## Expansion

A diagonal point is isolated from the rest of $V$ by $l$ coordinate changes at once, so attributing its different output to any one of those $l$ coordinates gives $l$ distinct minimal explanations.

## Sources

- A. Veliz-Cuba, V. Newsome-Slade, E. S. Dimitrova, "A unified approach to reverse engineering and data selection for unique network identification", *SIAM Journal on Applied Dynamical Systems* 23(1) (2024), 592–615, Theorem 6, <https://doi.org/10.1137/22m1540570> (preprint arXiv:2212.05348).
