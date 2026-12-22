# Residual-based a posteriori error estimator and data oscillation

A residual-based a posteriori error estimator computes an explicit local indicator on each mesh simplex from the strong element PDE residual and the normal-flux jump across interior faces, using only the computed Galerkin solution and problem data.

Let $\Omega \subset \mathbb{R}^d$ ($d \in \{2, 3\}$) be a bounded polyhedral domain with conforming simplicial triangulation $\mathcal{T}_h$, let $V_{h,0} \subset H^1_0(\Omega)$ be the degree-$r$ Lagrange space, and let $u_h \in V_{h,0}$ be the Galerkin solution of $-\Delta u = f$ ($f \in L^2(\Omega)$). For each $T \in \mathcal{T}_h$, let $\mathcal{E}_T^{\mathrm{int}}$ be the set of interior $(d-1)$-faces $E \subset \partial T$, and for $E = T_+ \cap T_-$ define the normal-derivative jump $\llbracket \nabla u_h \cdot \mathbf{n}_E \rrbracket = (\nabla u_h|_{T_+} - \nabla u_h|_{T_-}) \cdot \mathbf{n}_E$.

The local residual error indicator $\eta_T(u_h, f)$ and global estimator $\eta(u_h, f)$ are

$$
\eta_T(u_h, f)^2 = h_T^2 \|f + \Delta u_h\|_{L^2(T)}^2 + \frac{1}{2} \sum_{E \in \mathcal{E}_T^{\mathrm{int}}} h_E \bigl\| \llbracket \nabla u_h \cdot \mathbf{n}_E \rrbracket \bigr\|_{L^2(E)}^2, \qquad \eta(u_h, f) = \Bigl( \sum_{T \in \mathcal{T}_h} \eta_T(u_h, f)^2 \Bigr)^{1/2}.
$$

With $f_T$ denoting the $L^2(T)$-orthogonal projection of $f$ onto $\mathcal{P}_{r-1}(T)$ (e.g. cell mean for $r = 1$), the local and global data oscillation are

$$
\operatorname{osc}_T(f) = h_T \|f - f_T\|_{L^2(T)}, \qquad \operatorname{osc}(f, \mathcal{T}_h) = \Bigl( \sum_{T \in \mathcal{T}_h} \operatorname{osc}_T(f)^2 \Bigr)^{1/2}.
$$

## Depends on

- [Unisolvence and H¹-conformity of simplicial Lagrange finite elements](../lagrange-elements-and-bramble-hilbert/simplicial-lagrange-finite-elements.md)
- [Weak solution of a divergence-form elliptic equation](../../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-solution-on.md)
- [Sobolev space $H^1_0(U)$](../../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md)

## Proof depends on

- [Unisolvence and H¹-conformity of simplicial Lagrange finite elements](../lagrange-elements-and-bramble-hilbert/simplicial-lagrange-finite-elements.md)

## Sources

- [R. Verfürth, A posteriori error estimation and adaptive mesh-refinement techniques, *J. Comput. Appl. Math.* 50 (1994), 67–83](https://doi.org/10.1016/0377-0427(94)90290-9), Section 2, pp. 69–72.
- [M. Ainsworth and J. T. Oden, *A Posteriori Error Estimation in Finite Element Analysis*, Wiley, 2000](https://doi.org/10.1002/9781118032824), Chapter 2, Section 2.2, pp. 19–22.
