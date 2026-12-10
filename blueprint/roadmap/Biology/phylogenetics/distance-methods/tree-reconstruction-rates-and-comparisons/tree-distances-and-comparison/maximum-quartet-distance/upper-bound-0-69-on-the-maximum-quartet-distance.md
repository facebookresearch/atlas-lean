# Upper bound 0.69 on the maximum quartet distance

This page is about how far apart two unrooted binary phylogenetic trees on the same taxa can be under the quartet distance, the number of four-taxon subsets on which the two trees induce different topologies. It asks how large this distance can be compared with the number of all four-taxon subsets.

Throughout, a **phylogenetic tree** on a taxon set $\mathcal X$ is an unrooted binary tree (every internal vertex of degree $3$, that is, the tree is trivalent) whose leaves are labelled bijectively by $\mathcal X$. A **quartet** $[ab|cd]$ on four taxa is the unrooted binary tree separating $\{a,b\}$ from $\{c,d\}$; a phylogenetic tree $T$ on a taxon set $\mathcal X$ **displays** $[ab|cd]$ if the paths from $a$ to $b$ and from $c$ to $d$ in $T$ are disjoint. For two phylogenetic trees $T_1, T_2$ on the same $n$ taxa, the **quartet distance** $\mathrm{qd}(T_1,T_2)$ is $\binom n4$ minus the number of quartets displayed by both trees, i.e. the number of four-taxon subsets on which they induce different topologies. Here $\binom n4$ is the number of four-element subsets of the $n$ taxa, and $o(1)$ denotes a quantity that tends to $0$ as $n \to \infty$.

**Theorem.** For all phylogenetic trees $T_1, T_2$ on $n$ leaves,

$$\mathrm{qd}(T_1,T_2) \le (0.69 + o(1))\binom n4.$$

## Expansion

View the pair $(T_1,T_2)$ as a single combinatorial structure (a tree-pair) and count, among its $4$-leaf sub-structures, the induced copies of the configuration $cr_4$ in which the two trees disagree; the quartet distance is exactly this count. Flag algebras express densities of small sub-configurations as polynomial identities via the chain rule, $p_\sigma(F_1,\dots,F_m;F) = \prod_i p_\sigma(F_i;F) + O(1/n)$ for products of flags, and Cauchy–Schwarz-type inequalities become a semidefinite program over all tree-pairs of a fixed small order. Solving that program numerically and rounding to an exact certificate (controlled by elementary matrix-norm bounds) gives the density bound $0.69$.

## Sources

- Noga Alon, Humberto Naves, Benny Sudakov, "On the maximum quartet distance between phylogenetic trees", arXiv (2015). Section 1, Theorem 1.2. <https://doi.org/10.48550/arXiv.1505.04344>. Published version: SIAM Journal on Discrete Mathematics 30(2) (2016), 718–735, <https://doi.org/10.1137/15m1041754>; the locator above refers to the arXiv version.
