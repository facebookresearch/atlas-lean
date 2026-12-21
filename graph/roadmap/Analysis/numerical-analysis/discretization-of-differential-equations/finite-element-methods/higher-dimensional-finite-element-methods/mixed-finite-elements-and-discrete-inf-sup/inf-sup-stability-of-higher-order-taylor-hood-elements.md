# Discrete inf-sup stability of higher-order Taylor–Hood elements

For $d \in \{2, 3\}$ and every degree $k \ge 3$, the continuous Taylor–Hood pair $(\mathcal{P}_k^d, \mathcal{P}_{k-1})$ satisfies the discrete inf-sup condition uniformly in the mesh on shape-regular simplicial partitions in which every simplex has an interior vertex.

Let $d \in \{2, 3\}$, let $\Omega \subset \mathbb{R}^d$ be a bounded open polytope that is a connected bounded Lipschitz domain, and let $\{\mathcal{T}_h\}$ be a family of conforming partitions of $\overline{\Omega}$ into closed $d$-simplices with $h_T / \rho_T \le \sigma$ for every simplex $T$ of every $\mathcal{T}_h$ ($h_T$ the diameter, $\rho_T$ the inradius), such that every simplex has at least one vertex in the interior of $\Omega$. For an integer $k \ge 3$ let

$$
V_h = \bigl\{ v \in H^1_0(\Omega; \mathbb{R}^d) \cap C^0(\overline{\Omega}; \mathbb{R}^d) : v|_T \in \mathcal{P}_k(T)^d \bigr\}, \qquad Q_h = \Bigl\{ q \in C^0(\overline{\Omega}) : q|_T \in \mathcal{P}_{k-1}(T),\ \int_\Omega q \,dx = 0 \Bigr\}.
$$

Then there is $\beta_0 = \beta_0(\Omega, k, \sigma) > 0$, independent of $h$, such that

$$
\inf_{q_h \in Q_h \setminus \{0\}} \ \sup_{v_h \in V_h \setminus \{0\}} \frac{\int_\Omega \operatorname{div}(v_h)\, q_h \,dx}{\|\nabla v_h\|_{L^2(\Omega)} \, \|q_h\|_{L^2(\Omega)}} \ \ge\ \beta_0.
$$

The degree $k = 2$ is on [Discrete inf-sup stability of the lowest-order Taylor–Hood element](inf-sup-stability-of-the-lowest-order-taylor-hood-element.md).

## Depends on

- [Unisolvence and H¹-conformity of simplicial Lagrange finite elements](../lagrange-elements-and-bramble-hilbert/simplicial-lagrange-finite-elements.md)
- [Shape-regular triangulations and affine reference-element Sobolev scaling](../lagrange-elements-and-bramble-hilbert/shape-regular-triangulation-and-affine-scaling.md)
- [Bounded Lipschitz domain](../../../../../partial-differential-equations/elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)
- [Sobolev space $H^1_0(U)$](../../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [Discrete Ladyzhenskaya–Babuška–Brezzi inf-sup stability and Fortin's criterion](discrete-lbb-inf-sup-and-fortin-criterion.md)

## Proof depends on

- [Discrete Ladyzhenskaya–Babuška–Brezzi inf-sup stability and Fortin's criterion](discrete-lbb-inf-sup-and-fortin-criterion.md)
- [Bounded right inverse of the divergence on bounded Lipschitz domains](bounded-right-inverse-of-the-divergence-on-lipschitz-domains.md)
- [Shape-regular triangulations and affine reference-element Sobolev scaling](../lagrange-elements-and-bramble-hilbert/shape-regular-triangulation-and-affine-scaling.md)

## Expansion

A good expansion follows a source read first-hand for degrees $k \ge 3$ and splits the proof into pages for its local steps, as the lowest-order page does for $k = 2$. Two routes are known: a macroelement or local bubble argument controlling the mesh-weighted pressure gradient, combined with quasi-interpolation of a continuous right inverse of the divergence (as in Verfürth's proof for $k = 2$ in the plane, described in the Remarks of the lowest-order page); or a Fortin operator, which Diening, Storn and Tscherpel credit to V. Girault and L. R. Scott, A quasi-local interpolation operator preserving the discrete divergence, *Calcolo* 40 (2003), 1–19 (not read; unverified), for $k \ge d$ (Section 1, p. 672 of their paper cited on the lowest-order page).

## Remarks

The source's claims beyond the statement above. D. N. Arnold's lecture notes state that the Taylor–Hood family with continuous velocities of degree $r \ge 2$ and continuous pressures of degree $r - 1$ is stable under a weak restriction on the mesh, and that it has been shown to generalize to three dimensions (Chapter 8, Section 11.3, pp. 148–149).

## Sources

- [D. Boffi, F. Brezzi, and M. Fortin, *Mixed Finite Element Methods and Applications*, Springer, 2013](https://doi.org/10.1007/978-3-642-36519-5), Section 8.8, Theorems 8.8.1 and 8.8.2, pp. 488–496 (not read; unverified).
- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 12, Section 12.6, pp. 346–352 (not read; unverified).
- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 8, Section 11.3, pp. 148–149. <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
