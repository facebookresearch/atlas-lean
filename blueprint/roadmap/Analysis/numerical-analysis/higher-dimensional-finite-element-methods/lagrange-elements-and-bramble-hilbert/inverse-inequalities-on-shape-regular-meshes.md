# Inverse inequalities on shape-regular finite-element meshes

Because finite-element functions belong to a fixed finite-dimensional polynomial space on each element, higher Sobolev norms can be bounded by lower Sobolev norms at the cost of explicit negative powers of the element diameter.

Let $\mathcal{T}_h$ be a shape-regular family of simplicial triangulations of $\Omega \subset \mathbb{R}^d$ ($d \ge 1$) with shape constant $\sigma$, and let $P(\hat{T}) \subseteq W^{m,\infty}(\hat{T})$ be a fixed finite-dimensional reference space (such as $\mathcal{P}_r(\hat{T})$). For integers $0 \le \ell \le m$ and exponents $1 \le p, q \le \infty$, there exists a constant $C = C(d, P(\hat{T}), m, \ell, p, q, \sigma) > 0$ such that for every $T \in \mathcal{T}_h$ and every $v_h$ mapped affinely from $P(\hat{T})$,

$$
|v_h|_{W^{m,p}(T)} \le C \, h_T^{\ell - m + d/p - d/q} \, |v_h|_{W^{\ell,q}(T)}.
$$

In particular, on a quasi-uniform family (where $h_{\min} = \min_T h_T \ge c h$), the global $H^1$–$L^2$ inverse inequality holds:

$$
|v_h|_{H^1(\Omega)} \le C \, h^{-1} \|v_h\|_{L^2(\Omega)} \qquad \text{for all } v_h \in V_h.
$$

This implies the $O(h^{-2})$ stiffness-matrix condition-number growth for second-order elliptic FEM systems and underpins stability bounds for time-dependent and nonconforming discretizations. The proof maps to $\hat{T}$, uses equivalence of norms on the finite-dimensional space $P(\hat{T})$, and scales back to $T$.

## Depends on

- [Unisolvence and H¹-conformity of simplicial Lagrange finite elements](simplicial-lagrange-finite-elements.md)
- [Shape-regular triangulations and affine reference-element Sobolev scaling](shape-regular-triangulation-and-affine-scaling.md)

## Proof depends on

- [Shape-regular triangulations and affine reference-element Sobolev scaling](shape-regular-triangulation-and-affine-scaling.md)

## Sources

- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 4, Lemma 4.5.3, pp. 111–112.
- [P. G. Ciarlet, *The Finite Element Method for Elliptic Problems*, SIAM Classics, 2002](https://doi.org/10.1137/1.9780898719208), Chapter 3, Theorem 3.2.6, pp. 140–142.
