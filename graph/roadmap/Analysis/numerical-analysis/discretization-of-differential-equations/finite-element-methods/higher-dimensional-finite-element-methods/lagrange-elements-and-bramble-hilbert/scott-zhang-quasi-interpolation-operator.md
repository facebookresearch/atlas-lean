# Scott–Zhang quasi-interpolation operator for nonsmooth Sobolev functions

When a function lies only in $H^1(\Omega)$ in dimension $d \ge 2$, pointwise nodal evaluation is undefined; the Scott–Zhang quasi-interpolant replaces point evaluations with local dual-basis averages, preserving homogeneous boundary conditions and achieving optimal local approximation.

Let $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) be a bounded polyhedral domain with a shape-regular conforming simplicial triangulation $\mathcal{T}_h$ (shape constant $\sigma$), and let $V_h \subset H^1(\Omega)$ be the degree-$r$ ($r \ge 1$) Lagrange finite-element space with zero-boundary subspace $V_{h,0} = V_h \cap H^1_0(\Omega)$. For each Lagrange node $z_i$, pick a $(d-1)$-face (or $d$-simplex) $\sigma_i$ containing $z_i$ (choosing $\sigma_i \subset \partial\Omega$ whenever $z_i \in \partial\Omega$) and define $\Pi_h : W^{1,p}(\Omega) \to V_h$ by $\Pi_h u = \sum_i \bigl(\int_{\sigma_i} \psi_i u\bigr) \phi_i$ using the $L^2(\sigma_i)$-dual basis $\psi_i$. Then for $1 \le p \le \infty$:

1. (**Projection and boundary preservation**) $\Pi_h v_h = v_h$ for all $v_h \in V_h$, and $\Pi_h(W^{1,p}_0(\Omega)) \subseteq V_{h,0}$;
2. (**Local stability and approximation**) for every $T \in \mathcal{T}_h$, every integer $1 \le s \le r + 1$, every $0 \le m \le s$, and every $u \in W^{s,p}(\omega_T)$ (where $\omega_T$ is the patch of simplices sharing a vertex with $T$),

$$
|u - \Pi_h u|_{W^{m,p}(T)} \le C(d, r, p, \sigma) \, h_T^{s - m} |u|_{W^{s,p}(\omega_T)}.
$$

In particular, $\|\Pi_h u\|_{H^1(T)} \le C \|u\|_{H^1(\omega_T)}$ and $\|u - \Pi_h u\|_{L^2(T)} \le C h_T |u|_{H^1(\omega_T)}$ for every $u \in H^1(\Omega)$ without requiring $H^2$ regularity.

## Depends on

- [Unisolvence and H¹-conformity of simplicial Lagrange finite elements](simplicial-lagrange-finite-elements.md)
- [Shape-regular triangulations and affine reference-element Sobolev scaling](shape-regular-triangulation-and-affine-scaling.md)
- [Sobolev trace inequality on bounded Lipschitz domains and simplex faces](sobolev-trace-inequality-on-lipschitz-domains.md)
- [Sobolev space $H^1_0(U)$](../../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md)

## Proof depends on

- [Bramble–Hilbert lemma](bramble-hilbert-lemma.md)
- [Shape-regular triangulations and affine reference-element Sobolev scaling](shape-regular-triangulation-and-affine-scaling.md)
- [Sobolev trace inequality on bounded Lipschitz domains and simplex faces](sobolev-trace-inequality-on-lipschitz-domains.md)

## Sources

- [L. R. Scott and S. Zhang, Finite element interpolation of nonsmooth functions satisfying boundary conditions, *Math. Comp.* 54 (1990), 483–493](https://doi.org/10.1090/S0025-5718-1990-1011446-7), Theorems 3.1 and 4.1, pp. 487–491.
- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 4, Section 4.8, Theorem 4.8.12, pp. 119–122.
