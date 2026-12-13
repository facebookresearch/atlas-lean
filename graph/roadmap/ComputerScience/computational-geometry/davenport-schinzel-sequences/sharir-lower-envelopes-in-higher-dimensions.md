# Sharir's almost-tight bound for lower envelopes in higher dimensions

The lower envelope of n algebraic surface patches of constant description complexity in general position in d dimensions has complexity O(n^{d-1+epsilon}) for every fixed epsilon greater than zero.

**Theorem (Sharir, 1994).** Let $d \ge 2$ and $b \ge 1$ be fixed. Consider $n \ge 1$ continuous partially defined functions $f_i : D_i \to \mathbb{R}$, where each domain $D_i \subseteq \mathbb{R}^{d-1}$ is closed and the domain and the graph of $f_i$ are semialgebraic sets, each defined by at most $b$ polynomial equalities and inequalities of degree at most $b$. Assume these surface patches are *in general position* in the sense that the coefficients of all polynomials used to define the patches are algebraically independent over $\mathbb{Q}$ (so no coincidences among the patches, their pairwise and triple intersections and their relative boundaries occur beyond those forced by dimension counting). For $x \in \mathbb{R}^{d-1}$ let $E(x) = \min\{f_i(x) : x \in D_i\}$ (undefined if no domain contains $x$), let $A(x)$ be the set of indices $i$ with $x \in D_i$ and $f_i(x) = E(x)$, and let $B(x)$ be the set of $i \in A(x)$ with $x$ in the relative boundary of $D_i$. The *minimization diagram* is the partition of $\mathbb{R}^{d-1}$ into the connected components of the sets $\{x : A(x) = A, B(x) = B\}$, its *faces*. For every $\varepsilon > 0$ there is $C = C(d, b, \varepsilon)$ such that the minimization diagram has at most $C\, n^{d-1+\varepsilon}$ faces.

General position rules out ties on open sets: two graphs meet in a set of dimension at most $d - 2$, and each face of the diagram is a connected semialgebraic set on which the same patches attain the minimum. The bound concerns this particular diagram. It is not claimed for every subdivision compatible with the minimizer map, and degenerate inputs are not covered by this statement.

## Expansion

The proof bounds the vertices of the minimization diagram. Faces of higher dimension are then controlled by the vertices plus diagrams of lower-dimensional subfamilies, using the restrictions of the patches to the intersection surfaces of two patches and to domain boundaries. Sharir charges each envelope vertex to vertices at level at most $k$ in arrangements of subfamilies of patches. A Clarkson–Shor random-sampling bound for patches of constant description complexity bounds the number of vertices at level at most $k$ by $O(k^{d-1})$ times the expected envelope complexity of a random sample of about $n/k$ patches. A careful local analysis of how envelope vertices arise turns this into a recurrence in which the exponent $d - 1 + \varepsilon$ propagates. The case $d = 2$ is the Davenport–Schinzel bound $\lambda_{s+2}(n) = O(n^{1+\varepsilon})$ for partially defined functions.

Key unstated prerequisites needed before this node is ready for formalization:

- Semialgebraic patches of constant description complexity, the general-position convention, and the minimization diagram with domain boundaries
- The Clarkson–Shor bound for vertices at level at most $k$, extended from hyperplanes to surface patches of constant description complexity
- Lower envelopes of partially defined univariate functions and Davenport–Schinzel sequences (the case $d = 2$)

## Depends on

- [Lower envelopes of functions are Davenport–Schinzel sequences](lower-envelopes-of-functions-are-davenport-schinzel-sequences.md)
- [Lower envelopes of partially defined functions](lower-envelopes-of-partially-defined-functions.md)

## Proof depends on

- [Lower envelopes of functions are Davenport–Schinzel sequences](lower-envelopes-of-functions-are-davenport-schinzel-sequences.md)
- [Lower envelopes of partially defined functions](lower-envelopes-of-partially-defined-functions.md)
- [Clarkson–Shor bound on the at-most-k level](../randomized-incremental-construction/clarkson-shor-at-most-k-level-bound.md)

## Sources

- M. Sharir, "Almost tight upper bounds for lower envelopes in higher dimensions", *Discrete & Computational Geometry* 12 (1994), 327–345, [https://doi.org/10.1007/bf02574384](https://doi.org/10.1007/bf02574384) (main theorem).
