# Cylinder criterion for unique unsigned min-sets

This page asks which input sets of a discrete network node identify its unsigned wiring diagram uniquely, whatever outputs the experiments return. It answers the question in terms of how the inputs sit in the grid of states, using cylinders and Hamming paths.

**Setting.** A discrete network node is modelled by an unknown function $f : \{0,\dots,p-1\}^n \to \{0,\dots,p-1\}$ of the variables $x_1,\dots,x_n$ (Boolean when $p = 2$). Data $\mathcal{D}$ consist of an input set $V \subseteq \{0,\dots,p-1\}^n$ and an output assignment $T : V \to \{0,\dots,p-1\}$. The support of a function is the set of variables on which it depends. A set $Y$ of variables is *feasible* if some function of only those variables fits the data. That is, some $g$ with $g(s) = T(s)$ for all $s \in V$ has its support contained in $Y$. A *min-set* (unsigned min-set) is a minimal feasible set (the unsigned wiring diagram).

**Definitions.** For points $s, s'$, the Hamming distance $d(s,s')$ is the number of coordinates in which they differ. A *cylinder* is a set $C = \{s : s_i = u_i \text{ for } i \in N\}$ that fixes the coordinates in some $N \subseteq \{1,\dots,n\}$ to given values $u_i$. A set is *connected* if any two of its points $a, b$ are joined by a path $a = s_0, s_1, \dots, s_k = b$ of points inside it with $d(s_{j-1}, s_j) = 1$ for each step. A single point is connected. $V$ is *cylindrically connected* if $C \cap V$ is connected for every cylinder $C$.

**Theorem.** For an input set $V$ the following are equivalent: (1) for every output assignment there is exactly one unsigned min-set; (2) for every cylinder $C$ and every connected $S \subsetneq C \cap V$ there is a connected $S'$ with $S \subsetneq S' \subseteq C\cap V$; (3) $V$ is cylindrically connected.

## Expansion

A variable $x_k$ is forced into every feasible set exactly when two inputs differing only in coordinate $k$ have different outputs. If $V$ is cylindrically connected, any two inputs with different outputs are joined, inside the smallest cylinder containing both, by a Hamming path, and some single step on that path must change the output; this pins down the variables uniquely. The result tells an experimentalist which perturbation designs suffice to identify the wiring diagram.

## Sources

- A. Veliz-Cuba, V. Newsome-Slade, E. S. Dimitrova, "A unified approach to reverse engineering and data selection for unique network identification", *SIAM Journal on Applied Dynamical Systems* 23(1) (2024), 592–615, Theorem thm:uniqueness_unsigned_Boolean (unique unsigned min-sets and cylindrical connectivity), <https://doi.org/10.1137/22m1540570> (preprint arXiv:2212.05348).
