# Fast algorithm for two-state parsimony distance

This page concerns the running time needed to compute the two-state maximum parsimony distance between two unrooted binary phylogenetic trees on the same n taxa, compared with earlier exponential-time algorithms.

**Setting.** Let $T, T'$ be unrooted binary phylogenetic trees on a taxon set $X$ with $|X| = n$. A *character* is a partition of $X$ into states; a *two-state* character has exactly two states. An *extension* of $f$ to $T$ labels all vertices, and the parsimony score $l_f(T)$ is the minimum number of edges with differently labeled ends over all extensions. The *two-state maximum parsimony distance* is

$$d^2_{MP}(T, T') = \max_{f \text{ two-state}} |l_f(T) - l_f(T')|.$$

Let $\alpha = (13384 + 8\sqrt{2793745})^{1/22} \approx 1.5895$ and let $\phi = (1+\sqrt{5})/2 \approx 1.6181$ be the golden ratio. $\mathrm{poly}(n)$ denotes a polynomial in $n$, and $O^*(\cdot)$ is $O(\cdot)$ with polynomial factors in $n$ suppressed.

**Theorem.** $d^2_{MP}(T, T')$ can be computed in $O(\alpha^{n} \cdot \mathrm{poly}(n))$ time, improving the $O^*(\phi^n)$ bound ($\phi$ the golden ratio) that follows from [Convex reduction of two-state parsimony distance](convex-reduction-of-two-state-parsimony-distance.md) alone and the trivial $O^*(2^n)$.

## Expansion

Counting matchings by a recursion over rooted subtrees bounds the search space, and the same recursion enumerates the candidates.

## Sources

- Steven Kelk, Ruben Meuwese and Stephan Wagner, "Convex Characters, Algorithms, and Matchings", SIAM Journal on Discrete Mathematics 38 (2024), 380–411, <https://doi.org/10.1137/21m1463999>; numbering as in arXiv:2111.12632: Theorem 7 (and Theorem 5 for the $O^*(\phi^n)$ bound).
