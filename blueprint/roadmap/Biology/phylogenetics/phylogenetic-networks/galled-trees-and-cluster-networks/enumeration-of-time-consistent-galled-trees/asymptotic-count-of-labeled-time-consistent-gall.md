# Asymptotic count of labeled time-consistent galled trees with g galls

This page is about time-consistent galled trees with $n$ labelled leaves and a fixed number $g$ of galls. It asks how the number of such trees grows as $n$ tends to infinity.

**Setting.** A galled tree is a rooted binary phylogenetic network in which every reticulation lies in its own cycle (gall), and the cycles are vertex-disjoint; it is *time-consistent* if the network can be drawn with node times so that the two parents of each reticulation are contemporaneous. Let $e_{n,g}$ be the number of time-consistent galled trees with $n$ labelled leaves and $g$ galls. In the statement, $e\approx2.71828$ is the base of the natural logarithm, and $n!$ and $(2g)!$ are factorials.

**Theorem.** For each fixed $g\ge 1$, as $n\to\infty$,
$$e_{n,g} \sim \frac{2^{2g-1}}{(2g)!\sqrt\pi}\,n^{2g-\frac32}\,2^{n}\,n! \sim \frac{2^{2g-1}\sqrt2}{(2g)!}\Big(\frac2e\Big)^{n}n^{n+2g-1}.$$

## Expansion

Each gall is specified by its sequence of pendant subtrees on the two sides of the cycle and the subtree below the reticulation, so the class is built from sequences and sets of trees. The dominant singularity is that of the tree generating function, a square-root singularity at $1/2$; each gall contributes a factor that raises the order of the pole in $(1-2t)^{-1/2}$, producing the polynomial factor $n^{2g}$. Transfer theorems then give the asymptotics. Many network classes with $k$ reticulations share the leading behaviour $\frac{2^{k-1}\sqrt2}{k!}(2/e)^n n^{n+2k-1}$; with $k = g$, the labeled formula matches it for $g = 1$ and is smaller by the factor $(2g-1)!!$ for $g \ge 2$.

## Sources

- L. Agranat-Tamir, M. Fuchs, B. Gittenberger, N. A. Rosenberg, "Enumerative combinatorics of unlabeled and labeled time-consistent galled trees", *Theoretical Computer Science* 1082 (2026), 116075, Section 4 (asymptotic formula for labeled time-consistent galled trees with a fixed number of galls), <https://doi.org/10.1016/j.tcs.2026.116075> (preprint arXiv:2504.16302).
