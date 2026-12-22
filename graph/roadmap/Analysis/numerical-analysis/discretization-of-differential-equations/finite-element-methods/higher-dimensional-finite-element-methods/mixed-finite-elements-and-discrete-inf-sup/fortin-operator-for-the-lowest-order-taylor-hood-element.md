# Fortin operator for the lowest-order Taylor–Hood element

In every dimension $d \ge 2$, on simplicial partitions in which every simplex has an interior vertex, there is a linear projection onto continuous piecewise quadratic vector fields that preserves the divergence tested against continuous piecewise affine pressures and is bounded in the gradient $L^p$ norm, uniformly in the mesh.

Let $d \ge 2$, let $\Omega \subset \mathbb{R}^d$ be a bounded open polytope and let $\mathcal{T}$ be a conforming partition of $\overline{\Omega}$ into closed $d$-simplices such that every simplex of $\mathcal{T}$ has at least one vertex in the interior of $\Omega$. Let $\sigma = \max_{T \in \mathcal{T}} h_T / \rho_T$ be its shape-regularity constant ($h_T$ the diameter and $\rho_T$ the inradius of $T$). Let $L_2(\mathcal{T})$ be the space of continuous vector fields $\overline{\Omega} \to \mathbb{R}^d$ whose restriction to each $T \in \mathcal{T}$ is a polynomial of degree at most $2$ in each component, and define the lowest-order Taylor–Hood spaces

$$
V_h = L_2(\mathcal{T}) \cap W^{1,1}_0(\Omega; \mathbb{R}^d), \qquad Q_h = \Bigl\{ q \in C^0(\overline{\Omega}) : q|_T \in \mathcal{P}_1(T) \text{ for all } T \in \mathcal{T},\ \int_\Omega q \,dx = 0 \Bigr\}.
$$

Then there is a linear operator $\Pi_h : W^{1,1}(\Omega; \mathbb{R}^d) \to L_2(\mathcal{T})$ such that:

1. (**Projection**) $\Pi_h w = w$ for every $w \in L_2(\mathcal{T})$, and $\Pi_h$ maps $W^{1,1}_0(\Omega; \mathbb{R}^d)$ into $V_h$;
2. (**Divergence preservation**) for every $v \in W^{1,1}_0(\Omega; \mathbb{R}^d)$ and every $q_h \in Q_h$,

    $$
    \int_\Omega \operatorname{div}(\Pi_h v)\, q_h \,dx = \int_\Omega \operatorname{div}(v)\, q_h \,dx;
    $$

3. (**Gradient bound**) for every $p \in [1, \infty]$ and every $v \in W^{1,p}(\Omega; \mathbb{R}^d)$,

    $$
    \|\nabla \Pi_h v\|_{L^p(\Omega)} \le C \, \|\nabla v\|_{L^p(\Omega)},
    $$

    where $C$ depends only on $d$ and $\sigma$; in particular it does not depend on $p$, on the mesh size or on the number of simplices.

## Depends on

- [Unisolvence and H¹-conformity of simplicial Lagrange finite elements](../lagrange-elements-and-bramble-hilbert/simplicial-lagrange-finite-elements.md)
- [Shape-regular triangulations and affine reference-element Sobolev scaling](../lagrange-elements-and-bramble-hilbert/shape-regular-triangulation-and-affine-scaling.md)

## Proof depends on

- [Divergence-correcting operator built from interior tangential edge bubbles](divergence-correcting-operator-from-tangential-edge-bubbles.md)
- [Scott–Zhang quasi-interpolation operator for nonsmooth Sobolev functions](../lagrange-elements-and-bramble-hilbert/scott-zhang-quasi-interpolation-operator.md)
- [Inverse inequalities on shape-regular finite-element meshes](../lagrange-elements-and-bramble-hilbert/inverse-inequalities-on-shape-regular-meshes.md)
- [Bramble–Hilbert lemma](../lagrange-elements-and-bramble-hilbert/bramble-hilbert-lemma.md)
- [Shape-regular triangulations and affine reference-element Sobolev scaling](../lagrange-elements-and-bramble-hilbert/shape-regular-triangulation-and-affine-scaling.md)

## Remarks

The source's claims beyond the statement above. The operator is $\Pi_h = \Pi_1 + \Pi_2(\mathrm{Id} - \Pi_1)$, where $\Pi_1$ is the Scott–Zhang operator applied componentwise and $\Pi_2$ is the divergence-correcting operator of the linked page (Section 2.4, equation (14), p. 679). It also satisfies local $W^{1,p}$ stability and approximation bounds on patches around each simplex (Propositions 2.4(b) and 2.5, pp. 679–681), and the global forms of these bounds (Corollary 2.6, p. 681). The source presents the construction as the first Fortin operator for this element in dimension $d \ge 3$ and credits the inf-sup stability for $d = 3$ to D. Boffi, Three-dimensional finite element methods for the Stokes problem, *SIAM J. Numer. Anal.* 34 (1997), 664–670 (not read; unverified) (Section 1, p. 672).

## Sources

- [L. Diening, J. Storn, and T. Tscherpel, Fortin operator for the Taylor–Hood element, *Numer. Math.* 150 (2022), 671–689](https://doi.org/10.1007/s00211-021-01260-1), Section 2.1 (Assumption 2.1, p. 673, and the spaces, p. 674), Section 2.4, Proposition 2.4 (pp. 679–680) and Corollary 2.6 (p. 681). The source says the constants depend only on $d$ and the shape regularity of $\mathcal{T}$; measuring it by $\sigma$ is this page's choice.
