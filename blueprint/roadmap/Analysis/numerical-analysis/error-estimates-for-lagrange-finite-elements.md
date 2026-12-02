# Error estimates for Lagrange finite elements

This node covers the a priori error analysis of conforming Lagrange finite elements on triangulations in two dimensions. Let $\Omega \subset \mathbb{R}^2$ be a polygon, $\mathcal T_h$ a family of triangulations of $\Omega$ with mesh size $h = \max_T h_T$ tending to $0$, and $V_h$ the Lagrange finite element space of degree $r \ge 1$ vanishing on $\partial\Omega$. For the Dirichlet problem $-\operatorname{div}(a \nabla u) = f$ in $\Omega$, $u = 0$ on $\partial\Omega$, with $a$ bounded above and below by positive constants and $f \in L^2(\Omega)$, let $u_h \in V_h$ be the Galerkin approximation. The main results are:

1. **Bramble–Hilbert lemma.** For a bounded Lipschitz domain $D$ and $r \ge 0$ there is $c = c(D, r)$ with $\inf_{p \in \mathcal P_r} \|u - p\|_{H^r(D)} \le c\, |u|_{H^{r+1}(D)}$ for all $u \in H^{r+1}(D)$.
2. **Interpolation estimates.** For the nodal interpolant $I_h$ into the Lagrange space of degree $r$ and $2 \le s \le r + 1$, $\|u - I_h u\|_{L^2(\Omega)} \le c\, h^s |u|_{H^s(\Omega)}$ with an absolute constant, and, if the family is shape regular (the ratios $h_T/\rho_T$ of diameter to inradius are bounded), $|u - I_h u|_{H^1(\Omega)} \le c'\, h^{s-1} |u|_{H^s(\Omega)}$ with $c'$ depending only on that bound.
3. **Error estimates.** On a shape-regular family, if $u \in H^{r+1}(\Omega)$ then $\|u - u_h\|_{H^1(\Omega)} \le c\, h^r \|u\|_{H^{r+1}(\Omega)}$, and if moreover the problem is $H^2$-regular, that is, for every $g \in L^2(\Omega)$ the solution $\varphi \in H^1_0(\Omega)$ of $-\operatorname{div}(a \nabla \varphi) = g$ lies in $H^2(\Omega)$ with $\|\varphi\|_{H^2(\Omega)} \le c_{\mathrm{reg}} \|g\|_{L^2(\Omega)}$, then $\|u - u_h\|_{L^2(\Omega)} \le c\, h^{r+1} \|u\|_{H^{r+1}(\Omega)}$. Boundedness of $a$ does not give this regularity even on a convex polygon (discontinuous coefficients produce solutions outside $H^2$); it holds, for instance, on a convex polygon when $a$ is smooth on $\bar\Omega$.

## Expansion

A good expansion has separate pages for: Sobolev spaces $H^k(D)$ on bounded Lipschitz domains, their seminorms and the Poincaré inequality; the Bramble–Hilbert lemma and its corollary for bounded projections onto $\mathcal P_r$; triangulations, the shape constant and shape regularity; the Lagrange element and its global space and nodal interpolant; the scaling argument giving the local interpolation estimate on one triangle; the global interpolation estimates; the $H^1$ estimate from Céa's lemma and the interpolation estimate; and the $L^2$ estimate from the Aubin–Nitsche duality argument under the $H^2$-regularity hypothesis, with a separate page for the regularity theorem on convex polygons with smooth coefficients. The one-dimensional case is already treated in detail by the finite element method in one dimension.

## Depends on

- [Céa's lemma, infimum form](c-a-s-lemma/norm-sub-galerkin-solution-le-i-inf.md)
- [Existence and uniqueness of weak solutions of the abstract Poisson problem](../partial-differential-equations/weak-solutions-of-elliptic-equations/exists-unique-weak-solution.md)

## Proof depends on

- [Aubin–Nitsche lemma, infimum form](aubin-nitsche-lemma/aubin-nitsche-core.md)

## Related topics

- [Finite element method in one dimension](finite-element-method-in-one-dimension/README.md)
- [Strang's lemma](strang-s-lemma/README.md)
- [Banach–Nečas–Babuška theorem](banach-ne-as-babu-ka-theorem/README.md)

## Sources

- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, version prepared for 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 4, Section 7: Theorem 4.1 (Poincaré inequality), Theorem 4.2 (Bramble–Hilbert lemma), Corollary 4.3, Theorems 4.4–4.6 (interpolation estimates, shape constant $\sigma_T = h_T/\rho_T$); Section 8, the $H^1$ estimate (4.10) and, in Section 8.2, the $L^2$ estimate by duality under the assumption that the dual problem is $H^2$-regular, which the notes say holds for a convex Lipschitz or smooth domain with a smooth coefficient. <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
- T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*, online edition, Section 10.6, "The Galerkin method". <https://fncbook.com/galerkin>
