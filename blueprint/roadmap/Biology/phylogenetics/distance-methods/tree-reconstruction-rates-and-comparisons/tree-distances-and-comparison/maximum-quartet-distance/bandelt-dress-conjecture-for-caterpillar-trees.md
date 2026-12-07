# Bandelt–Dress conjecture for caterpillar trees

This page is about the largest quartet distance between two phylogenetic trees on the same taxa when both trees are caterpillars, whose internal vertices lie on one path. It asks whether, for this class, the maximum distance matches asymptotically the average distance between two random trees, as Bandelt and Dress conjectured for all trees.

Throughout, a **phylogenetic tree** on a taxon set $\mathcal X$ is an unrooted binary tree (every internal vertex of degree $3$, that is, the tree is trivalent) whose leaves are labelled bijectively by $\mathcal X$. A **quartet** $[ab|cd]$ on four taxa is the unrooted binary tree separating $\{a,b\}$ from $\{c,d\}$; a phylogenetic tree $T$ on a taxon set $\mathcal X$ **displays** $[ab|cd]$ if the paths from $a$ to $b$ and from $c$ to $d$ in $T$ are disjoint. For two phylogenetic trees $T_1, T_2$ on the same $n$ taxa, the **quartet distance** $\mathrm{qd}(T_1,T_2)$ is $\binom n4$ minus the number of quartets displayed by both trees, i.e. the number of four-taxon subsets on which they induce different topologies. Here $\binom n4$ is the number of four-element subsets of the $n$ taxa, and $o(1)$ denotes a quantity that tends to $0$ as $n \to \infty$. A **caterpillar** is a tree whose internal vertices lie on one path.

Two independent uniform random phylogenetic trees on the same $n$ taxa have $\mathbb E[\mathrm{qd}(T_1,T_2)] = \tfrac23\binom n4$. The **Bandelt–Dress conjecture** states that the maximum is asymptotically the same: the largest quartet distance between two phylogenetic trees on $n$ taxa is $\max \mathrm{qd} = (\tfrac23 + o(1))\binom n4$.

**Theorem.** For phylogenetic caterpillar trees $T_1, T_2$ on $n$ leaves,

$$\mathrm{qd}(T_1,T_2) \le \Big(\frac23 + o(1)\Big)\binom n4,$$

so the Bandelt–Dress conjecture holds for caterpillars.

## Expansion

For caterpillars, each tree is encoded by a linear order of its leaves, and the flag-algebra method applied to pairs of orders reaches the conjectured constant $2/3$.

## Sources

- Noga Alon, Humberto Naves, Benny Sudakov, "On the maximum quartet distance between phylogenetic trees", arXiv (2015). Section 1, Theorem 1.3 (proved in Section 4). <https://doi.org/10.48550/arXiv.1505.04344>. Published version: SIAM Journal on Discrete Mathematics 30(2) (2016), 718–735, <https://doi.org/10.1137/15m1041754>; the locator above refers to the arXiv version.
