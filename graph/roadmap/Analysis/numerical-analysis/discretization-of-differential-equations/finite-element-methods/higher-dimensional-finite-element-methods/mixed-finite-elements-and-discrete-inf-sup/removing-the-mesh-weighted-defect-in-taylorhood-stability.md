# Removing the mesh-weighted defect in Taylor–Hood stability

Let $d\in\{2,3\}$ and let $\Omega\subset\mathbb R^d$ be a bounded open polytope that is a connected Lipschitz domain. Fix an integer $k\ge 3$ and a shape bound $\sigma\ge 1$. Consider conforming partitions $\mathcal T_h$ of $\overline\Omega$ into finitely many closed nondegenerate $d$-simplices such that every simplex $T$ has a vertex in $\Omega$ and $h_T/\rho_T\le\sigma$. Here $h_T$ is the diameter of $T$, $\rho_T$ its inradius and $h=\max_T h_T$.

Write $\mathcal P_r(T)$ for real polynomials of total degree at most $r$ on $T$. The continuous Taylor–Hood velocity and pressure spaces are

$$
\begin{aligned}
V_h&=\{v\in H^1_0(\Omega;\mathbb R^d)\cap C^0(\overline\Omega;\mathbb R^d):
  v|_T\in\mathcal P_k(T)^d\text{ for every }T\},\\
Q_h&=\left\{q\in C^0(\overline\Omega;\mathbb R):
  q|_T\in\mathcal P_{k-1}(T)\text{ for every }T,\quad \int_\Omega q\,dx=0\right\}.
\end{aligned}
$$

There is a constant $\beta_0=\beta_0(\Omega,k,\sigma)>0$ such that on every such partition,

$$
\inf_{q_h\in Q_h\setminus\{0\}}\ \sup_{v_h\in V_h\setminus\{0\}}
\frac{\int_\Omega q_h\,\operatorname{div}v_h\,dx}
{\|\nabla v_h\|_{L^2(\Omega)}\,\|q_h\|_{L^2(\Omega)}}\ge\beta_0.
$$

The matrix norm in the velocity gradient integral is the Frobenius norm. The bound may depend on $k$, but it is independent of the mesh size and does not require quasi-uniformity.

## Depends on

- [Bounded Lipschitz domain](../../../../../partial-differential-equations/elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md) and [the zero-trace Sobolev space](../../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [Simplicial Lagrange spaces](../lagrange-elements-and-bramble-hilbert/simplicial-lagrange-finite-elements.md) and [shape-regular triangulations](../lagrange-elements-and-bramble-hilbert/shape-regular-triangulation-and-affine-scaling.md)
- [Discrete inf-sup condition](discrete-lbb-inf-sup-and-fortin-criterion.md)

## Proof depends on

- [Edge-direction test of a weighted discrete pressure gradient](edge-direction-test-of-a-weighted-discrete-pressure-gradient.md)
- [Bounded right inverse of the divergence](bounded-right-inverse-of-the-divergence-on-lipschitz-domains.md): for mean-zero $q\in L^2(\Omega)$, a field $w\in H^1_0(\Omega;\mathbb R^d)$ with $\operatorname{div}w=q$ and $\|\nabla w\|_{L^2(\Omega)}\le C\|q\|_{L^2(\Omega)}$
- [Scott–Zhang quasi-interpolation](../lagrange-elements-and-bramble-hilbert/scott-zhang-quasi-interpolation-operator.md) applied componentwise to $w$: the continuous piecewise affine field $I_h w$ has zero trace and satisfies the following estimate on the patch $\omega_T$ of elements sharing a vertex with $T$, with $C$ independent of the mesh.

    $$
    h_T^{-1}\|w-I_h w\|_{L^2(T)}+\|\nabla(w-I_h w)\|_{L^2(T)}
    \le C\|\nabla w\|_{L^2(\omega_T)}.
    $$

- [Weak partial derivatives](../../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md) and [Poincaré's inequality for zero boundary values](../../../../../function-spaces/sobolev-spaces-and-variational-foundations/poincare-inequality-for-w1p0.md)
- [Cauchy–Schwarz](../../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md) in $L^2$ and for the sum over simplices

## Remarks

The source's claims beyond the statement above.

Arnold describes stability of the continuous degree-$r$, degree-$(r-1)$ family for $r\ge 2$ under a weak mesh restriction and mentions the extension to three dimensions. See Chapter 8, Section 11.3, pp. 148–149 (not read; unverified).

The [lowest-order result](inf-sup-stability-of-the-lowest-order-taylor-hood-element.md) covers $k=2$. Its remarks describe Verfürth's planar argument using a pressure gradient estimate and quasi-interpolation. See Verfürth, Lemma 3.1 and (3.6)–(3.10), pp. 178–179 (not read; unverified).

For $k\ge d$, Diening, Storn and Tscherpel credit a Fortin operator to V. Girault and L. R. Scott, *A quasi-local interpolation operator preserving the discrete divergence*, *Calcolo* 40 (2003), 1–19 (not read; unverified). See Diening, Storn and Tscherpel, *Fortin operator for the Taylor–Hood element*, Section 1, p. 672 (not read; unverified).

## Sources

For the Taylor–Hood setting:

- [D. Boffi, F. Brezzi, and M. Fortin, *Mixed Finite Element Methods and Applications*, Springer, 2013](https://doi.org/10.1007/978-3-642-36519-5), Section 8.8, Theorems 8.8.1 and 8.8.2, pp. 488–496 (not read; unverified).
- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 12, Section 12.6, pp. 346–352 (not read; unverified).
- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 8, Section 11.3, pp. 148–149 (not read; unverified). <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>

The main result is derived here.
