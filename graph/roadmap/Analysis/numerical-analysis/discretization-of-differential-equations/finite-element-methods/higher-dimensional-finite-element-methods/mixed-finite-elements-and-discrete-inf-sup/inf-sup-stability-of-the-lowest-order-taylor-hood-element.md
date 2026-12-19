# Discrete inf-sup stability of the lowest-order Taylor–Hood element

In every dimension $d \ge 2$, the continuous $\mathcal{P}_2$–$\mathcal{P}_1$ Taylor–Hood pair for the Stokes equations satisfies the discrete inf-sup condition with a constant that depends only on the domain, the dimension and the shape regularity, on simplicial partitions in which every simplex has an interior vertex.

Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be a bounded open polytope that is a connected bounded Lipschitz domain. Let $\sigma \ge 1$. Consider any conforming partition $\mathcal{T}$ of $\overline{\Omega}$ into closed $d$-simplices such that

- $h_T / \rho_T \le \sigma$ for every $T \in \mathcal{T}$, where $h_T$ is the diameter and $\rho_T$ the inradius of $T$, and
- every simplex $T \in \mathcal{T}$ has at least one vertex in the interior of $\Omega$.

Define the lowest-order Taylor–Hood velocity and pressure spaces

$$
V_h = \bigl\{ v \in H^1_0(\Omega; \mathbb{R}^d) \cap C^0(\overline{\Omega}; \mathbb{R}^d) : v|_T \in \mathcal{P}_2(T)^d \text{ for all } T \in \mathcal{T} \bigr\}, \qquad Q_h = \Bigl\{ q \in C^0(\overline{\Omega}) : q|_T \in \mathcal{P}_1(T) \text{ for all } T \in \mathcal{T},\ \int_\Omega q \,dx = 0 \Bigr\}.
$$

Then there is $\beta_0 > 0$, depending only on $\Omega$, $d$ and $\sigma$ and in particular not on the mesh size or on the number of simplices of $\mathcal{T}$, such that

$$
\inf_{q_h \in Q_h \setminus \{0\}} \ \sup_{v_h \in V_h \setminus \{0\}} \frac{\int_\Omega \operatorname{div}(v_h)\, q_h \,dx}{\|\nabla v_h\|_{L^2(\Omega)} \, \|q_h\|_{L^2(\Omega)}} \ \ge\ \beta_0.
$$

One may take $\beta_0 = \beta / C$, with $\beta$ the continuous inf-sup constant of $\Omega$ and $C$ the gradient bound for $p = 2$ of the Fortin operator, both from the pages linked below.

## Depends on

- [Unisolvence and H¹-conformity of simplicial Lagrange finite elements](../lagrange-elements-and-bramble-hilbert/simplicial-lagrange-finite-elements.md)
- [Shape-regular triangulations and affine reference-element Sobolev scaling](../lagrange-elements-and-bramble-hilbert/shape-regular-triangulation-and-affine-scaling.md)
- [Bounded Lipschitz domain](../../../../../partial-differential-equations/elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)
- [Sobolev space $H^1_0(U)$](../../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [Discrete Ladyzhenskaya–Babuška–Brezzi inf-sup stability and Fortin's criterion](discrete-lbb-inf-sup-and-fortin-criterion.md)
- [Fortin operator for the lowest-order Taylor–Hood element](fortin-operator-for-the-lowest-order-taylor-hood-element.md)
- [Bounded right inverse of the divergence on bounded Lipschitz domains](bounded-right-inverse-of-the-divergence-on-lipschitz-domains.md)

## Proof depends on

- [Discrete Ladyzhenskaya–Babuška–Brezzi inf-sup stability and Fortin's criterion](discrete-lbb-inf-sup-and-fortin-criterion.md)
- [Fortin operator for the lowest-order Taylor–Hood element](fortin-operator-for-the-lowest-order-taylor-hood-element.md)
- [Bounded right inverse of the divergence on bounded Lipschitz domains](bounded-right-inverse-of-the-divergence-on-lipschitz-domains.md)

## Remarks

The source's claims beyond the statement above. R. Verfürth works for $d = 2$ on a simply connected bounded polygon, with triangulations in which every triangle has a vertex in the interior of $\Omega$ and every triangle contains a disc of radius $c_0 h$ and lies in a disc of radius $c_0^{-1} h$ for one mesh size $h$ (Section 2, conditions (i)–(iii), p. 177). He proves the inf-sup bound for continuous piecewise linear velocities on the triangulation refined once at the edge midpoints (Proposition 3.3 with (2.5), p. 178), and states that the proof applies unchanged to continuous piecewise quadratic velocities on the original triangulation, the pair of this page (Section 5, p. 181). His proof bounds the supremum from below by a multiple of $h \|\nabla q_h\|_{L^2(\Omega)}$, using a lemma he credits to Bercovier and Pironneau and an inverse inequality (Lemma 3.1, p. 178, and (3.6), p. 179), bounds it from below by a constant minus a multiple of $h \|\nabla q_h\|_{L^2(\Omega)}$ when $\|q_h\|_{L^2(\Omega)} = 1$, using Clément interpolation of a continuous right inverse of the divergence ((3.7)–(3.9), p. 179), and takes the larger of the two bounds ((3.10), p. 179). He then applies Brezzi's abstract error estimate (Section 4, (4.1), p. 180).

Other pages state these related results. The [Brezzi quasi-optimal a priori error estimate for mixed finite elements](brezzi-mixed-fem-quasi-optimal-error-estimate.md) turns a uniform inf-sup bound into quasi-optimal error bounds. The higher-order pairs are on [Discrete inf-sup stability of higher-order Taylor–Hood elements](inf-sup-stability-of-higher-order-taylor-hood-elements.md).

## Sources

- [L. Diening, J. Storn, and T. Tscherpel, Fortin operator for the Taylor–Hood element, *Numer. Math.* 150 (2022), 671–689](https://doi.org/10.1007/s00211-021-01260-1), Section 1 (pp. 671–672: Fortin operators verify inf-sup stability), Assumption 2.1 (p. 673), Proposition 2.4(a) (p. 679) and Corollary 2.6 (p. 681).
- [M. Fortin, An analysis of the convergence of mixed finite element methods, *RAIRO Anal. Numér.* 11 (1977), 341–354](https://doi.org/10.1051/m2an/1977110403411), Lemma 4.1 and Proposition 4.1, pp. 346–349 (not read; unverified), the sufficiency direction stated on the linked Fortin criterion page.
- [L. Diening, M. Růžička, and K. Schumacher, A decomposition technique for John domains, *Ann. Acad. Sci. Fenn. Math.* 35 (2010), 87–114](https://doi.org/10.5186/aasfm.2010.3506), Theorem 5.2 (p. 103), for the continuous inf-sup constant through the linked page.
- [R. Verfürth, Error estimates for a mixed finite element approximation of the Stokes equations, *RAIRO Anal. Numér.* 18 (1984), 175–182](https://www.numdam.org/item/M2AN_1984__18_2_175_0/), Proposition 3.3 and Section 5, pp. 178–181 (the case $d = 2$ under the hypotheses in the Remarks).
- [D. Boffi, F. Brezzi, and M. Fortin, *Mixed Finite Element Methods and Applications*, Springer, 2013](https://doi.org/10.1007/978-3-642-36519-5), Section 8.8, Theorem 8.8.2, pp. 488–496 (not read; unverified). The boundary assumption above is the one Diening, Storn and Tscherpel cite from this theorem (p. 673).
