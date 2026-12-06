# Contraction and quasi-optimal convergence rate of adaptive FEM

For every bulk-marking parameter $\theta \in (0, 1]$, the standard adaptive FEM loop contracts a weighted combination of the energy error and residual estimator geometrically at each step, and for sufficiently small $\theta$ achieves the optimal algebraic convergence rate in the number of degrees of freedom.

Let $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) be a bounded polyhedral domain, fix a polynomial degree $r \ge 1$, and consider the AFEM loop with newest-vertex bisection starting from a compatibly labeled initial conforming triangulation $\mathcal{T}_0$ for the Poisson problem $-\Delta u = f$ in $\Omega$, $u = 0$ on $\partial\Omega$, with $f \in L^2(\Omega)$, and the residual estimator $\eta_k$ of the linked reliability page.

1. (**Contraction**) For every $\theta \in (0, 1]$, there exist constants $\gamma > 0$ and $\alpha \in (0, 1)$ depending only on $\mathcal{T}_0, r$, and $\theta$ such that for all $k \ge 0$,

$$
\|u - u_{k+1}\|_a^2 + \gamma \, \eta_{k+1}^2 \le \alpha^2 \bigl( \|u - u_k\|_a^2 + \gamma \, \eta_k^2 \bigr).
$$

2. (**Quasi-optimality**) If $\theta \in (0, \theta_*)$ (below a threshold determined by discrete reliability and estimator stability) and minimal-cardinality Dörfler marking is used, then whenever $(u, f)$ belongs to the nonlinear approximation class $\mathcal{A}_s$ of rate $s > 0$, defined by the best total error $\|u - v\|_a + \operatorname{osc}(f)$ over conforming refinements of $\mathcal{T}_0$ with $N$ more elements decaying like $N^{-s}$, the adaptive iterates satisfy (with the data oscillation $\operatorname{osc}_k(f)$ on $\mathcal{T}_k$)

$$
\|u - u_k\|_a + \operatorname{osc}_k(f) \le C \, |(u, f)|_{\mathcal{A}_s} \bigl( \#\mathcal{T}_k - \#\mathcal{T}_0 \bigr)^{-s}
$$

for all $k \ge 1$, recovering optimal complexity even in the presence of corner singularities where uniform refinement degrades.

## Depends on

- [Dörfler bulk marking and the adaptive finite element loop (AFEM)](dorfler-marking-and-adaptive-fem-loop.md)
- [Global reliability and local efficiency of the residual a posteriori estimator](global-reliability-and-local-efficiency-of-residual-estimator.md)

## Proof depends on

- [Global reliability and local efficiency of the residual a posteriori estimator](global-reliability-and-local-efficiency-of-residual-estimator.md)
- [Galerkin orthogonality](../../c-a-s-lemma/galerkin-orthogonality.md)

## Expansion

A complete decomposition requires separate pages for: (1) Galerkin orthogonality Pythagoras identity $\|u - u_{k+1}\|_a^2 = \|u - u_k\|_a^2 - \|u_{k+1} - u_k\|_a^2$; (2) estimator reduction $\eta_{k+1}^2 \le (1 + \delta)(1 - \lambda \theta^2) \eta_k^2 + (1 + \delta^{-1}) \Lambda_1 \|u_{k+1} - u_k\|_a^2$ under Dörfler marking and newest-vertex bisection; (3) discrete local reliability $\|u_{k+1} - u_k\|_a \le C \eta_k(\mathcal{R}_k)$ on the refined subset; (4) complexity bound of compatibly labeled newest-vertex bisection $\#\mathcal{T}_k - \#\mathcal{T}_0 \le C_{\mathrm{BDV}} \sum_{j=0}^{k-1} \#\mathcal{M}_j$ (Binev–Dahmen–DeVore / Stevenson); and (5) optimality of minimal Dörfler marking in the approximation class $\mathcal{A}_s$.

## Sources

- [J. M. Cascon, C. Kreuzer, R. H. Nochetto, and K. G. Siebert, Quasi-optimal convergence rate for an adaptive finite element method, *SIAM J. Numer. Anal.* 46 (2008), 2524–2550](https://doi.org/10.1137/07069047X), Theorems 4.1 and 5.11, pp. 2536–2546.
