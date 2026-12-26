# Divergence-correcting operator built from interior tangential edge bubbles

On a simplicial partition in which every simplex has an interior vertex, a locally $L^1$-stable linear map into the span of interior tangential edge bubbles reproduces the moments of the divergence against every hat function.

Let $d \ge 2$, let $\Omega \subset \mathbb{R}^d$ be a bounded open polytope and let $\mathcal{T}$ be a conforming partition of $\overline{\Omega}$ into closed $d$-simplices. Use the notation of [Divergence moments of tangential edge bubble functions](divergence-moments-of-tangential-edge-bubbles.md): nodes $\mathcal{N}$, edges $\mathcal{E}$, hat functions $\varphi_i$. Let $\mathcal{N}^\circ \subset \mathcal{N}$ be the nodes in the interior of $\Omega$, $\mathcal{E}^\circ \subset \mathcal{E}$ the interior edges, those not contained in $\partial\Omega$, and assume:

- every simplex $T \in \mathcal{T}$ has at least one vertex in $\mathcal{N}^\circ$.

Let $V_{\mathrm{tan}} = \operatorname{span}\{\varphi_i \varphi_j (j - i) : [i, j] \in \mathcal{E}^\circ\}$, a space of continuous piecewise quadratic vector fields vanishing on $\partial\Omega$. For $T \in \mathcal{T}$ let $\omega_0(T)$ be the union of the simplices of $\mathcal{T}$ that share a vertex with $T$, and $\omega_1(T)$ the union of those that share an edge with $T$. Let $\sigma = \max_{T \in \mathcal{T}} h_T / \rho_T$ be the shape-regularity constant of $\mathcal{T}$, with $h_T$ the diameter and $\rho_T$ the inradius of $T$. Then there is a linear operator $\Pi_2 : L^1(\Omega; \mathbb{R}^d) \to V_{\mathrm{tan}}$ such that:

1. (**Divergence moments**) for every $v \in W^{1,1}_0(\Omega; \mathbb{R}^d)$ and every node $k \in \mathcal{N}$,

    $$
    \int_\Omega \operatorname{div}(\Pi_2 v)\, \varphi_k \,dx = \int_\Omega \operatorname{div}(v)\, \varphi_k \,dx;
    $$

2. (**Local stability**) for every $v \in L^1(\Omega; \mathbb{R}^d)$ and every $T \in \mathcal{T}$,

    $$
    \|\Pi_2 v\|_{L^\infty(T)} \le C \, \frac{1}{|\omega_0(T)|} \int_{\omega_0(T)} |v| \,dx,
    $$

    and if $T \cap \partial\Omega = \emptyset$ the same bound holds with $\omega_0(T)$ replaced by $\omega_1(T)$.

The constant $C$ depends only on $d$ and $\sigma$. (The source says that $C$ depends only on $d$ and the shape regularity of $\mathcal{T}$; measuring it by $\sigma$ is this page's choice.)

## Depends on

- [Divergence moments of tangential edge bubble functions](divergence-moments-of-tangential-edge-bubbles.md)
- [Unisolvence and H¹-conformity of simplicial Lagrange finite elements](../lagrange-elements-and-bramble-hilbert/simplicial-lagrange-finite-elements.md)
- [Shape-regular triangulations and affine reference-element Sobolev scaling](../lagrange-elements-and-bramble-hilbert/shape-regular-triangulation-and-affine-scaling.md)

## Proof depends on

- [Divergence moments of tangential edge bubble functions](divergence-moments-of-tangential-edge-bubbles.md)
- [Shape-regular triangulations and affine reference-element Sobolev scaling](../lagrange-elements-and-bramble-hilbert/shape-regular-triangulation-and-affine-scaling.md)

## Remarks

The source's claims beyond the statement above. The source builds $\Pi_2$ explicitly. For an edge $[i, j] \subset \partial\Omega$ the assumption gives an interior node $m$ with $[i, m], [j, m] \in \mathcal{E}^\circ$, and the modified bubble $\psi_{i,j} = b_{i,m} + b_{m,j}$ replaces $b_{i,j}$, while $\psi_{i,j} = b_{i,j}$ for $[i, j] \in \mathcal{E}^\circ$ (Section 2.2, p. 676). Then $\Pi_2 v = \sum_{[i, j] \in \mathcal{E}} \int_\Omega v \cdot (\varphi_j \nabla\varphi_i - \varphi_i \nabla\varphi_j) \,dx \; \psi_{j,i}$ (Section 2.3, equation (11), p. 677).

## Sources

- [L. Diening, J. Storn, and T. Tscherpel, Fortin operator for the Taylor–Hood element, *Numer. Math.* 150 (2022), 671–689](https://doi.org/10.1007/s00211-021-01260-1), Assumption 2.1 (p. 673), Section 2.3, Proposition 2.3 and its proof, pp. 676–678.
