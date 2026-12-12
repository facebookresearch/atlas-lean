# Wechselberger secondary canard bifurcations at odd eigenvalue ratios

At a folded node of a three-dimensional slow-fast system, secondary canards bifurcate from the weak canard near the odd integer values of the inverse eigenvalue ratio, and away from all resonances the number of maximal canards is two plus the number of odd integers passed.

Let the slow-fast system $x' = f(x,y,\varepsilon)$, $y' = \varepsilon g(x,y,\varepsilon)$ with $x \in \mathbb{R}$, $y \in \mathbb{R}^2$ satisfy the folded-node hypotheses of the [Szmolyan-Wechselberger theorem](szmolyan-wechselberger-folded-node-maximal-canards.md), with eigenvalue ratio $\mu \in (0,1)$ depending smoothly on a parameter, and let $0 < \varepsilon \ll 1$.

**Theorem (Wechselberger, 2005).** Under the hypotheses above, fix an integer $K \ge 1$ and a compact set $\Lambda \subset (1/(2K + 3), 1)$ containing no $\mu$ with $\mu^{-1} \in \mathbb{N}$. Then there is $\varepsilon_0 > 0$ such that for $0 < \varepsilon < \varepsilon_0$ and $\mu \in \Lambda$ all maximal canards near the folded node are transverse intersections of the slow manifolds, and their number is

$$
N(\mu) = 2 + k \qquad \text{where } 2k + 1 < \mu^{-1} < 2k + 3, \ k \in \{0, 1, \dots, K\} .
$$

Moreover, for each $k \ge 1$ the $k$-th secondary canard bifurcates from the weak canard at a value $\mu_k(\varepsilon)$ with $\mu_k(\varepsilon) \to (2k + 1)^{-1}$ as $\varepsilon \to 0$; compactness of $\Lambda$ keeps these shifted values outside $\Lambda$ for small $\varepsilon$. The secondary canards bound rotational sectors of the funnel, which organize mixed-mode oscillations.

## Depends on

- [Szmolyan-Wechselberger maximal canards at a folded node](szmolyan-wechselberger-folded-node-maximal-canards.md)

## Proof depends on

- [Szmolyan-Wechselberger maximal canards at a folded node](szmolyan-wechselberger-folded-node-maximal-canards.md)
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Variational equation along the weak canard in the blown-up chart and its Hermite-type eigenvalue problem.
2. Transversality away from resonances and the bifurcation of secondary canards near mu = 1/(2k+1).
3. Rotational sectors of the funnel and their role in the return map for mixed-mode oscillations.

## Sources

- [M. Wechselberger, *Existence and bifurcation of canards in R^3 in the case of a folded node*, SIAM J. Appl. Dyn. Syst. 4 (2005), 101-139](https://doi.org/10.1137/030601995)
