# Boolean cylinder criterion for signed min-sets

This page asks which Boolean input sets identify the signed wiring diagram of a network node, which records activators and inhibitors, whatever outputs the experiments return. It answers the question in terms of how the inputs sit in the hypercube, using cylinders and Hamming paths.

**Setting.** A Boolean network node is modelled by an unknown function $f : \{0,1\}^n \to \{0,1\}$ of the variables $x_1,\dots,x_n$. Data $\mathcal{D}$ consist of a Boolean input set $V \subseteq \{0,1\}^n$ and an output assignment $T : V \to \{0,1\}$. A function is *unate* if each variable $x_i$ either does not affect it, or is an *activator* (increasing $x_i$ never decreases the output), or is an *inhibitor* (increasing $x_i$ never increases the output). The signed support of a unate function is the set of symbols $x_i$ for its activators and $\overline{x_i}$ for its inhibitors. A set $Y$ of such symbols is *feasible* if some unate $g$ with $g(s) = T(s)$ for all $s \in V$ has its signed support contained in $Y$. A *signed min-set* is a minimal feasible set. It is the wiring diagram that also records whether each variable acts as an activator or inhibitor. The data *come from a unate function* if $T$ is the restriction to $V$ of some unate function.

**Definitions.** For points $s, s'$, the Hamming distance $d(s,s')$ is the number of coordinates in which they differ. A *cylinder* is a set $C = \{s : s_i = u_i \text{ for } i \in N\}$ that fixes the coordinates in some $N \subseteq \{1,\dots,n\}$ to given values $u_i$. A set is *connected* if any two of its points $a, b$ are joined by a path $a = s_0, s_1, \dots, s_k = b$ of points inside it with $d(s_{j-1}, s_j) = 1$ for each step. A single point is connected. $V$ is *cylindrically connected* if $C \cap V$ is connected for every cylinder $C$.

**Theorem.** For a Boolean input set $V \subseteq \{0,1\}^n$ the following are equivalent: (1) every output assignment has at most one signed min-set; (2) for every cylinder $C$ and every connected $S \subsetneq C \cap V$ there is a connected $S'$ with $S \subsetneq S' \subseteq C\cap V$; (3) $V$ is cylindrically connected. If these conditions hold and if moreover the data come from a unate function, the signed min-set exists and is unique.

## Expansion

The result tells an experimentalist which perturbation designs suffice to identify the wiring diagram.

## Sources

- A. Veliz-Cuba, V. Newsome-Slade, E. S. Dimitrova, "A unified approach to reverse engineering and data selection for unique network identification", *SIAM Journal on Applied Dynamical Systems* 23(1) (2024), 592–615, Theorem thm:uniqueness_signed_Boolean (Boolean input sets and signed min-sets), <https://doi.org/10.1137/22m1540570> (preprint arXiv:2212.05348).
