# Uniqueness criterion for unsigned min-sets

This page asks which input sets of a discrete network node let the data single out one unsigned wiring diagram, whatever outputs the experiments return. It answers the question by a combinatorial property of how the inputs lie in the grid $\{0,\dots,p-1\}^n$.

**Setting.** A discrete network node is modelled by an unknown function $f : \{0,\dots,p-1\}^n \to \{0,\dots,p-1\}$ (Boolean when $p = 2$). Data $\mathcal{D}$ consist of an input set $V \subseteq \{0,\dots,p-1\}^n$ and an output assignment $T : V \to \{0,\dots,p-1\}$. A set of variables $Y \subseteq \{x_1,\dots,x_n\}$ is *feasible* if some function of only those variables fits the data, that is, some $g$ with $g(s) = T(s)$ for all $s \in V$ depends on no variable outside $Y$. An *unsigned min-set* is a minimal feasible set (the unsigned wiring diagram).

**Definitions.** For points $s, s'$, the Hamming distance $d(s,s')$ is the number of coordinates in which $s$ and $s'$ differ. A *cylinder* is a set $C = \{s : s_i = u_i \text{ for } i \in N\}$ that fixes the coordinates in some $N \subseteq \{1,\dots,n\}$ to some values $u_i$. A set is *connected* if any two points are joined by a path of points at Hamming distance 1 inside it (a set with one point is connected). $V$ is *cylindrically connected* if $C \cap V$ is connected for every cylinder $C$.

**Theorem.** For an input set $V$ the following are equivalent:
1. for every output assignment there is exactly one unsigned min-set;
2. for every cylinder $C$ and every connected $S \subsetneq C \cap V$ there is a connected $S'$ with $S \subsetneq S' \subseteq C\cap V$;
3. $V$ is cylindrically connected.

## Expansion

A variable $x_k$ is forced into every feasible set exactly when two inputs differing only in coordinate $k$ have different outputs. If $V$ is cylindrically connected, any two inputs with different outputs are joined, inside the smallest cylinder containing both, by a Hamming path, and some single step on that path must change the output; this pins down the variables uniquely. The result tells an experimentalist which perturbation designs suffice to identify the wiring diagram.

## Sources

- A. Veliz-Cuba, V. Newsome-Slade, E. S. Dimitrova, "A unified approach to reverse engineering and data selection for unique network identification", *SIAM Journal on Applied Dynamical Systems* 23(1) (2024), 592–615, Theorem 7, <https://doi.org/10.1137/22m1540570> (preprint arXiv:2212.05348).
