# Global reliability and local efficiency of the residual a posteriori estimator

The residual-based a posteriori error estimator is equivalent to the true energy error up to higher-order data oscillation: it provides both a guaranteed global upper bound (reliability) and an element-patch lower bound (local efficiency).

Let $\Omega \subset \mathbb{R}^d$ ($d \in \{2, 3\}$) be a bounded polyhedral domain with a shape-regular conforming simplicial triangulation $\mathcal{T}_h$ (shape constant $\sigma$), let $u \in H^1_0(\Omega)$ solve $-\Delta u = f$ ($f \in L^2(\Omega)$), and let $u_h \in V_{h,0}$ be its degree-$r$ Lagrange Galerkin approximation. Then there exist constants $C_{\mathrm{rel}}, C_{\mathrm{eff}} > 0$ depending only on $d, r$, and $\sigma$ (independent of $h, u$, and $f$) such that:

1. (**Global reliability**)

$$
|\nabla(u - u_h)|_{L^2(\Omega)} \le C_{\mathrm{rel}} \, \eta(u_h, f);
$$

2. (**Local efficiency**) for every simplex $T \in \mathcal{T}_h$, letting $\omega_T$ denote the union of $T$ and its face-adjacent neighbors,

$$
\eta_T(u_h, f) \le C_{\mathrm{eff}} \Bigl( |\nabla(u - u_h)|_{L^2(\omega_T)} + \Bigl( \sum_{T' \subset \omega_T} \operatorname{osc}_{T'}(f)^2 \Bigr)^{1/2} \Bigr).
$$

Reliability uses Galerkin orthogonality $\int \nabla(u - u_h) \cdot \nabla(e - \Pi_h e) = \sum_T \int_T (f + \Delta u_h)(e - \Pi_h e) - \sum_E \int_E \llbracket \nabla u_h \cdot \mathbf{n}_E \rrbracket (e - \Pi_h e)$ with the Scott–Zhang quasi-interpolant $\Pi_h e$ and trace/approximation bounds. Local efficiency uses Verfürth's element bubble $b_T = \prod_{j=0}^d \lambda_j$ and face bubble $b_E$ test functions together with inverse inequalities.

## Depends on

- [Residual-based a posteriori error estimator and data oscillation](residual-a-posteriori-error-estimator.md)
- [Scott–Zhang quasi-interpolation operator for nonsmooth Sobolev functions](../lagrange-elements-and-bramble-hilbert/scott-zhang-quasi-interpolation-operator.md)
- [Galerkin orthogonality](../../c-a-s-lemma/galerkin-orthogonality.md)

## Proof depends on

- [Residual-based a posteriori error estimator and data oscillation](residual-a-posteriori-error-estimator.md)
- [Scott–Zhang quasi-interpolation operator for nonsmooth Sobolev functions](../lagrange-elements-and-bramble-hilbert/scott-zhang-quasi-interpolation-operator.md)
- [Sobolev trace inequality on bounded Lipschitz domains and simplex faces](../lagrange-elements-and-bramble-hilbert/sobolev-trace-inequality-on-lipschitz-domains.md)
- [Inverse inequalities on shape-regular finite-element meshes](../lagrange-elements-and-bramble-hilbert/inverse-inequalities-on-shape-regular-meshes.md)
- [Galerkin orthogonality](../../c-a-s-lemma/galerkin-orthogonality.md)

## Sources

- [R. Verfürth, A posteriori error estimation and adaptive mesh-refinement techniques, *J. Comput. Appl. Math.* 50 (1994), 67–83](https://doi.org/10.1016/0377-0427(94)90290-9), Section 2, Propositions 2.1 and 2.2, pp. 70–74.
- [M. Ainsworth and J. T. Oden, *A Posteriori Error Estimation in Finite Element Analysis*, Wiley, 2000](https://doi.org/10.1002/9781118032824), Chapter 2, Sections 2.2–2.3.3, Theorems 2.2 and 2.3, pp. 20–32.
