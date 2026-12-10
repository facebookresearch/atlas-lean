# Diagonals force many signed min-sets

This page looks at input sets that contain a point far, in Hamming distance, from all the other inputs. It asks what such a point means for the number of signed wiring diagrams, which record activators and inhibitors, that the data can leave possible for a network node.

**Setting.** A discrete network node is modelled by an unknown function $f : \{0,\dots,p-1\}^n \to \{0,\dots,p-1\}$ of the variables $x_1,\dots,x_n$ (Boolean when $p = 2$). Data $\mathcal{D}$ consist of an input set $V \subseteq \{0,\dots,p-1\}^n$ and an output assignment $T : V \to \{0,\dots,p-1\}$. $V$ is Boolean when $V \subseteq \{0,1\}^n$. A function is *unate* if each variable $x_i$ either does not affect it, or is an *activator* (increasing $x_i$ never decreases the output), or is an *inhibitor* (increasing $x_i$ never increases the output). The signed support of a unate function is the set of symbols $x_i$ for its activators and $\overline{x_i}$ for its inhibitors. A set $Y$ of such symbols is *feasible* if some unate $g$ with $g(s) = T(s)$ for all $s \in V$ has its signed support contained in $Y$. A *signed min-set* is a minimal feasible set. It is the wiring diagram that also records whether each variable acts as an activator or inhibitor.

**Definitions.** $V$ has a *diagonal of length $l$* if $V$ has at least two points and some point $q \in V$ (the diagonal point) differs from every other point of $V$ in at least $l \ge 2$ coordinates. Equivalently, the smallest number of coordinates in which $q$ differs from another point of $V$ is at least $l$. The diagonal point is a *corner* if each of its coordinates is $0$ or $p-1$, the smallest or the largest state.

**Theorem.** If $V$ has a diagonal of length $l$, some output assignment has (for Boolean $V$, or when the diagonal point is a corner) at least $l$ signed min-sets.

## Expansion

A diagonal point is isolated from the rest of $V$ by $l$ coordinate changes at once, so attributing its different output to any one of those $l$ coordinates gives $l$ distinct minimal explanations.

## Sources

- A. Veliz-Cuba, V. Newsome-Slade, E. S. Dimitrova, "A unified approach to reverse engineering and data selection for unique network identification", *SIAM Journal on Applied Dynamical Systems* 23(1) (2024), 592–615, the unnumbered theorem for Boolean $V$ that follows Theorem thm:diag_unsigned, and Theorem thm:diag_signed (corner diagonal point), <https://doi.org/10.1137/22m1540570> (preprint arXiv:2212.05348).
