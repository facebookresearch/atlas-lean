# Discrete LBB inf-sup stability of Taylor–Hood elements for the Stokes equations

For the incompressible Stokes saddle-point system, the continuous Taylor–Hood pair $([\mathcal{P}_k]^d, \mathcal{P}_{k-1})$ with $k \ge 2$ satisfies the discrete LBB inf-sup condition uniformly in the mesh size on shape-regular triangulations without boundary-locked simplices.

Let $\Omega \subset \mathbb{R}^d$ ($d \in \{2, 3\}$) be a bounded polyhedral domain and let $\{\mathcal{T}_h\}$ be a shape-regular family of conforming simplicial triangulations such that every simplex $T \in \mathcal{T}_h$ has at least one vertex in the interior of $\Omega$ (which implies in particular that every simplex has at most one face on $\partial\Omega$). For any integer $k \ge 2$, define the Taylor–Hood velocity and zero-mean pressure spaces

$$
V_h = \bigl\{ \mathbf{v}_h \in [H^1_0(\Omega)]^d : \mathbf{v}_h|_T \in [\mathcal{P}_k(T)]^d \bigr\}, \qquad Q_h = \bigl\{ q_h \in C^0(\overline{\Omega}) \cap L^2_0(\Omega) : q_h|_T \in \mathcal{P}_{k-1}(T) \bigr\}.
$$

Then there exists $\beta_0 = \beta_0(\Omega, k, \sigma) > 0$, independent of $h$, such that

$$
\inf_{q_h \in Q_h \setminus \{0\}} \sup_{\mathbf{v}_h \in V_h \setminus \{0\}} \frac{\int_\Omega (\operatorname{div} \mathbf{v}_h) q_h\,dx}{\|\nabla \mathbf{v}_h\|_{L^2(\Omega)} \|q_h\|_{L^2(\Omega)}} \ge \beta_0.
$$

In contrast, the equal-order pair $([\mathcal{P}_1]^d, \mathcal{P}_1)$ and the low-order pair $([\mathcal{P}_1]^d, \mathcal{P}_0)$ fail uniform LBB stability and suffer spurious pressure checkerboard modes.

## Depends on

- [Unisolvence and H¹-conformity of simplicial Lagrange finite elements](../lagrange-elements-and-bramble-hilbert/simplicial-lagrange-finite-elements.md)
- [Discrete Ladyzhenskaya–Babuška–Brezzi inf-sup stability and Fortin's criterion](discrete-lbb-inf-sup-and-fortin-criterion.md)
- [Brezzi quasi-optimal a priori error estimate for mixed finite elements](brezzi-mixed-fem-quasi-optimal-error-estimate.md)

## Proof depends on

- [Discrete Ladyzhenskaya–Babuška–Brezzi inf-sup stability and Fortin's criterion](discrete-lbb-inf-sup-and-fortin-criterion.md)
- [Shape-regular triangulations and affine reference-element Sobolev scaling](../lagrange-elements-and-bramble-hilbert/shape-regular-triangulation-and-affine-scaling.md)

## Expansion

A complete decomposition requires separate pages for: (1) Verfürth's trick splitting $\|q_h\|_{L^2}$ into a continuous $H^1$-divergence term and a mesh-weighted pressure-gradient term $(\sum_T h_T^2 \|\nabla q_h\|_{L^2(T)}^2)^{1/2}$; (2) edge/interior bubble velocity test functions controlling $h_T \|\nabla q_h\|_{L^2(T)}$ on every simplex (Boffi 1994 / Stenberg macroelement technique); (3) Clément or Scott–Zhang quasi-interpolation for the continuous divergence part; and (4) combining both bounds with Brezzi's mixed error estimate to obtain $O(h^k)$ velocity $H^1$ and pressure $L^2$ convergence.

## Sources

- [D. Boffi, F. Brezzi, and M. Fortin, *Mixed Finite Element Methods and Applications*, Springer, 2013](https://doi.org/10.1007/978-3-642-36519-5), Section 8.8, Theorems 8.8.1 and 8.8.2, pp. 488–496.
- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 12, Section 12.6, pp. 346–352.
