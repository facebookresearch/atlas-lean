# Asymptotic count of unlabeled time-consistent galled trees with g galls

This page is about unlabeled time-consistent galled trees with $n$ leaves and a fixed number $g$ of galls. It asks how the number of such trees grows as $n$ tends to infinity.

**Setting.** A galled tree is a rooted binary phylogenetic network in which every reticulation lies in its own cycle (gall), and the cycles are vertex-disjoint; it is *time-consistent* if the network can be drawn with node times so that the two parents of each reticulation are contemporaneous. Let $E_{n,g}$ be the number of unlabeled time-consistent galled trees with $n$ leaves and $g$ galls. The unlabeled rooted binary trees (the case $g=0$) are counted by $U(t) = t + \frac12[U(t)^2 + U(t^2)]$, with $U_n \sim \frac{\gamma}{2\sqrt\pi}n^{-3/2}\rho^{-n}$ for Otter's constants $\gamma\approx1.13000$ and $\rho\approx0.4027$. Here $U(t)=\sum_{n\ge1}U_n t^n$, where $U_n$ is the number of unlabeled rooted binary trees with $n$ leaves; $\rho$ is the radius of convergence of $U(t)$, and $\gamma$ is the constant in this asymptotic form of $U_n$.

**Theorem.** For each fixed $g\ge 1$, as $n\to\infty$,
$$E_{n,g} \sim \frac{2^{2g-1}}{(2g)!\,\gamma^{4g-1}\sqrt\pi}\,n^{2g-\frac32}\rho^{-n}.$$

## Expansion

Each gall is specified by its sequence of pendant subtrees on the two sides of the cycle and the subtree below the reticulation, so the class is built from sequences and multisets of trees. The dominant singularity is that of the tree generating function, a square-root singularity at $\rho$; each gall contributes a factor that raises the order of the pole in $(1-t/\rho)^{-1/2}$, producing the polynomial factor $n^{2g}$. Transfer theorems then give the asymptotics.

## Sources

- L. Agranat-Tamir, M. Fuchs, B. Gittenberger, N. A. Rosenberg, "Enumerative combinatorics of unlabeled and labeled time-consistent galled trees", *Theoretical Computer Science* 1082 (2026), 116075, Section 2.1 (recalled there from Theorem 10 of Agranat-Tamir et al. 2024b), <https://doi.org/10.1016/j.tcs.2026.116075> (preprint arXiv:2504.16302).
