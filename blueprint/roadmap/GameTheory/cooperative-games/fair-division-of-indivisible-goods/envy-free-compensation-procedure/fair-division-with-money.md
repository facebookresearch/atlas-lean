# Fair division with money and envy-free pricing

A finite set $I = \{1, \dots, n\}$ of players, $n \ge 1$, shares a finite set $K$ of objects. An *assignment* is a tuple $(B_1, \dots, B_n)$ of pairwise disjoint subsets of $K$ with union $K$ (bundles may be empty); the admissible assignments form a nonempty set $\mathcal{B}$ that is closed under permuting the bundles among the players: if $(B_1, \dots, B_n) \in \mathcal{B}$ and $\pi$ is a permutation of $I$, then $(B_{\pi(1)}, \dots, B_{\pi(n)}) \in \mathcal{B}$. Within that condition $\mathcal{B}$ may restrict how the objects are bundled. Each player $i$ has a bid function $b_i : 2^K \to \mathbb{R}$, and the group must pay a total cost $C \in \mathbb{R}$, split into contributions $c_1, \dots, c_n$ with $\sum_i c_i = C$. Player $i$'s utility from bundle $B$ at price $c$ is $u_i(B, c) = b_i(B) - c$.

An admissible assignment $(B_1, \dots, B_n)$ is *utilitarian* if it maximizes $\sum_i b_i(B_i)$ over $\mathcal{B}$. Contributions $(c_1, \dots, c_n)$ for an assignment $(B_1, \dots, B_n)$ are *envy-free* if $u_i(B_i, c_i) \ge u_i(B_j, c_j)$ for all players $i, j$. The assignment satisfies the *qualification condition* if $\sum_{j=1}^n b_i(B_j) \ge C$ for every player $i$.

## Depends on

None.

## Proof depends on

None; this page states definitions, which have no proof.

## Sources

- C.-J. Haake, M. G. Raith and F. E. Su, "Bidding for envy-freeness: A procedural approach to n-player fair-division problems", *Social Choice and Welfare* 19 (2002), 723–749, <https://doi.org/10.1007/s003550100149>; published version, hosted by Harvey Mudd College: <https://math.hmc.edu/wp-content/uploads/sites/10/2019/06/Bidding-for-envy-freeness.pdf>. Section 2: Assumptions 1–3, the set of assignments (whose restrictions must be player-anonymous), the quasi-linear utilities, utilitarian assignments and envy-freeness.
