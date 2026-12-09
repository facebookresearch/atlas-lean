# Sign-pattern inference from steady-state samples

Which interaction types between the taxa of a community can be read off from steady-state abundance samples alone, without assuming a particular population dynamics model? This page relates the sign pattern of each row of the community's Jacobian to pairs of observed equilibria that share a taxon.

**Model.** Abundances $x = (x_1, \dots, x_N) \in \mathbb R_{\ge 0}^N$ of $N$ taxa follow

$$\dot x_i = x_i\, f_i(x), \qquad i = 1, \dots, N,$$

with $f_i$ continuously differentiable and no immigration. A steady-state sample is a non-trivial equilibrium $x^I$ whose set of present taxa is $I \subseteq \{1, \dots, N\}$, so $f_i(x^I) = 0$ for every $i \in I$. The interaction types are the signs of the Jacobian $J_{ij}(x) = \partial f_i / \partial x_j$: $J_{ij} > 0$ ($< 0$, $= 0$) means taxon $j$ promotes (inhibits, does not affect) the growth of taxon $i$. Assume $\operatorname{sign} J(x)$ is constant on $\mathbb R_{\ge 0}^N$. Write $J_{i\cdot}(x)$ for the $i$-th row of $J(x)$ and $s_i \in \{-, 0, +\}^N$ for its sign pattern, the vector of the signs of its entries. Let $\mathcal I_i$ be the collection of observed samples containing taxon $i$. For $I, K \in \mathcal I_i$, let $S_{I,K}$ be the set of sign patterns of vectors $y \in \mathbb R^N$ orthogonal to $x^K - x^I$, that is, with $y^{\mathsf T}(x^K - x^I) = 0$.

**Theorem.** Under these assumptions, for any $I, K \in \mathcal I_i$,
$$0 = f_i(x^K) - f_i(x^I) = y^{\mathsf T} (x^K - x^I), \qquad y = \int_0^1 J_{i\cdot}\bigl(x^I + \sigma (x^K - x^I)\bigr)^{\mathsf T}\, d\sigma,$$
and $y$ has the same sign pattern $s_i$ as the $i$-th row of $J$. Hence $s_i \in \hat S_i = \bigcap_{I, K \in \mathcal I_i} S_{I,K}$, where $S_{I,K}$ is the set of sign patterns of vectors orthogonal to $x^K - x^I$.

The vector $y$ depends on the pair $(I, K)$, so a single vector orthogonal to all differences need not exist. With enough independent samples, $\hat S_i$ shrinks to $\{-a, 0, a\}$ for a single pattern $a$ (here $-a$ is the pattern with every sign of $a$ reversed and $0$ the all-zero pattern), and knowing the sign of one nonzero entry (for example $J_{ii} < 0$, self-limitation) fixes $s_i$. If more patterns remain, the data cannot distinguish them, whatever the algorithm.

## Depends on

None.

## Proof depends on

None.

## Expansion

The orthogonality relation is the fundamental theorem of calculus applied to $f_i$ along the segment joining two equilibria at which taxon $i$ is present; the line segment lies in the nonnegative orthant, where the sign assumption holds. Geometrically each difference vector defines a hyperplane through the origin, and the admissible sign patterns are the orthants (including lower-dimensional faces) that every such hyperplane crosses; intersecting over all sample pairs is a finite combinatorial computation, exhaustive for small communities and heuristic for larger ones. Applied to an eight-species synthetic soil community, 50 of 64 interaction signs matched the pairwise-culture ground truth.

## Sources

- Y. Xiao, M. T. Angulo, J. Friedman, M. K. Waldor, S. T. Weiss, Y.-Y. Liu, "Mapping the ecological networks of microbial communities", Nature Communications (2017), Supplementary Note 1, "Inferring the sign-pattern", Theorem 2. <https://doi.org/10.1038/s41467-017-02090-2> (PMC5725606).
