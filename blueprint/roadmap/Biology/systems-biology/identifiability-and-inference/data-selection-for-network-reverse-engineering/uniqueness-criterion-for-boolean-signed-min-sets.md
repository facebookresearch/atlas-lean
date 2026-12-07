# Uniqueness criterion for Boolean signed min-sets

This page asks which Boolean input sets let the data single out one signed wiring diagram, which records activators and inhibitors, whatever outputs the experiments return. It answers the question by a combinatorial property of how the inputs lie in the hypercube $\{0,1\}^n$.

**Setting.** A Boolean network node is modelled by an unknown function $f : \{0,1\}^n \to \{0,1\}$. Data $\mathcal{D}$ consist of an input set $V \subseteq \{0,1\}^n$ and an output assignment $T : V \to \{0,1\}$. A function is *unate* if each variable $x_i$ either does not affect it, or acts as an *activator* (raising $x_i$ never lowers the output), or acts as an *inhibitor* (raising $x_i$ never raises the output). Its *signed support* is the set of literals $x_i$ for its activators and $\overline{x_i}$ for its inhibitors. A set $Y$ of literals from $\{x_1,\dots,x_n,\overline{x_1},\dots,\overline{x_n}\}$ is *feasible* if some unate function $g$ with $g(s) = T(s)$ for all $s \in V$ has signed support inside $Y$. A *signed min-set* is a minimal feasible set of literals: a wiring diagram that additionally records whether each variable acts as an activator or inhibitor. The data *come from a unate function* if $T$ is the restriction to $V$ of some unate function.

**Definitions.** For points $s, s'$, the Hamming distance $d(s,s')$ is the number of coordinates in which $s$ and $s'$ differ. A *cylinder* is a set $C = \{s : s_i = u_i \text{ for } i \in N\}$ that fixes the coordinates in some $N \subseteq \{1,\dots,n\}$ to some values $u_i$. A set is *connected* if any two points are joined by a path of points at Hamming distance 1 inside it (a set with one point is connected). $V$ is *cylindrically connected* if $C \cap V$ is connected for every cylinder $C$.

**Theorem.** For a Boolean input set $V \subseteq \{0,1\}^n$ the following are equivalent, and when they hold and the data come from a unate function, the signed min-set exists and is unique:
1. every output assignment has at most one signed min-set;
2. for every cylinder $C$ and every connected $S \subsetneq C \cap V$ there is a connected $S'$ with $S \subsetneq S' \subseteq C\cap V$;
3. $V$ is cylindrically connected.

## Expansion

The result tells an experimentalist which perturbation designs suffice to identify the wiring diagram.

## Sources

- A. Veliz-Cuba, V. Newsome-Slade, E. S. Dimitrova, "A unified approach to reverse engineering and data selection for unique network identification", *SIAM Journal on Applied Dynamical Systems* 23(1) (2024), 592–615, Theorem 8, <https://doi.org/10.1137/22m1540570> (preprint arXiv:2212.05348).
