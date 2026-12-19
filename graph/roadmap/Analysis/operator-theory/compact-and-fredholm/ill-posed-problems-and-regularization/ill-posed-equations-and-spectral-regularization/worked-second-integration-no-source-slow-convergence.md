# Arbitrarily slow convergence for 1D second integration without a source condition

Dropping the source condition $x^\dagger = (T^* T)^{1/2} w$ on the 1D second-integration operator $T$ ($\sigma_k = k^{-2}$) destroys every uniform algebraic convergence rate in $\delta$: by Schock's Banach–Steinhaus theorem convergence can be arbitrarily slow.

**Theorem (Hypothesis-removal check).** Let $T : L^2(0, \pi) \to L^2(0, \pi)$ be the [1D Dirichlet second-integration operator](second-integration-compact-operator-svd.md) with singular system $(k^{-2}, e_k, e_k)_{k \ge 1}$.

**No uniform algebraic rate:** For any convergent linear regularization method $(R_\alpha, \alpha(\delta))$ and any positive decay function $\psi(\delta) \to 0^+$ (in particular, $\psi(\delta) = \delta^\gamma$ for every $\gamma > 0$), there exists $x^\dagger \in L^2(0, \pi)$ such that

$$
\limsup_{\delta \to 0^+} \frac{1}{\psi(\delta)} \sup_{\|y^\delta - T x^\dagger\|_{L^2} \le \delta} \|R_{\alpha(\delta)} y^\delta - x^\dagger\|_{L^2} = \infty.
$$

## Depends on

- [Singular system of the 1D Dirichlet second-integration operator](second-integration-compact-operator-svd.md)
- [Schock's theorem on arbitrarily slow convergence](schock-arbitrarily-slow-convergence.md)

## Proof depends on

- [Singular system of the 1D Dirichlet second-integration operator](second-integration-compact-operator-svd.md)
- [Schock's theorem on arbitrarily slow convergence](schock-arbitrarily-slow-convergence.md)
- [Uniform boundedness principle (Banach–Steinhaus theorem)](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/uniform-boundedness-principle.md)

## Sources

- E. Schock, [*Approximate solution of ill-posed equations: arbitrarily slow convergence vs. superconvergence*](https://doi.org/10.1007/978-3-0348-9317-6_20), ISNM 73, Birkhäuser, 1985, 234–243.
- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Section 3.2.
