# Boolean diagonals force multiple signed min-sets

This page asks how a Boolean input set can fail to identify the signed wiring diagram, which records activators and inhibitors. It looks at one input that differs from every other input in many coordinates, and asks how many signed minimal wiring diagrams some choice of outputs can then allow.

**Setting.** A Boolean network node is modelled by an unknown function $f : \{0,1\}^n \to \{0,1\}$ of the variables $x_1,\dots,x_n$. Data $\mathcal{D}$ consist of an input set $V \subseteq \{0,1\}^n$ and an output assignment $T : V \to \{0,1\}$, which gives each input $s \in V$ an output $T(s)$. A function $g : \{0,1\}^n \to \{0,1\}$ is *unate* if each variable $x_i$ either does not affect $g$, or acts as an *activator* of $g$ (changing $x_i$ from 0 to 1 never lowers the output), or acts as an *inhibitor* of $g$ (changing $x_i$ from 0 to 1 never raises the output). The *signed support* of a unate $g$ is the set of literals made of $x_i$ for each activator $x_i$ of $g$ and $\overline{x_i}$ for each inhibitor $x_i$ of $g$. A set $Y$ of literals from $\{x_1,\dots,x_n,\overline{x_1},\dots,\overline{x_n}\}$ is *feasible* if some unate function $g$ with $g(s) = T(s)$ for all $s \in V$ has signed support contained in $Y$. A *signed min-set* is a minimal feasible set of literals: a wiring diagram that additionally records whether each variable acts as an activator or inhibitor.

**Definition.** $V$ has a *diagonal* if some point $v \in V$ differs from every other point of $V$ in at least two coordinates. The *length* $l$ of the diagonal is the largest number such that $v$ differs from every other point of $V$ in at least $l$ coordinates, so $l \ge 2$.

**Theorem.** If $V \subseteq \{0,1\}^n$ has a diagonal of length $l$, then there is an output assignment $T$ with at least $l$ signed min-sets.

## Expansion

A diagonal point is isolated from the rest of $V$ by $l$ coordinate changes at once, so attributing its different output to any one of those $l$ coordinates gives $l$ distinct minimal explanations.

## Sources

- A. Veliz-Cuba, V. Newsome-Slade, E. S. Dimitrova, "A unified approach to reverse engineering and data selection for unique network identification", *SIAM Journal on Applied Dynamical Systems* 23(1) (2024), 592–615, Theorem 5 (the Boolean form of the diagonal theorem for signed min-sets), <https://doi.org/10.1137/22m1540570> (preprint arXiv:2212.05348).
