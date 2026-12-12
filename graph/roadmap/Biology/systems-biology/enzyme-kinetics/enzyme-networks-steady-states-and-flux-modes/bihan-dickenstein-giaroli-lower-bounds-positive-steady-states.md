# Bihan-Dickenstein-Giaroli theorem: regular subdivisions give lower bounds on positive steady states and multistationarity regions

Positively decorated simplices of a regular subdivision of the support of a steady-state system each produce a nondegenerate positive steady state for suitable parameters, giving lower bounds and explicit multistationarity regions.

Let $f_1,\dots,f_d$ be real polynomials in $x\in(0,\infty)^d$ with common finite support $\mathcal A\subset\mathbb Z^d$ and coefficient matrix $C$, as arising from steady-state equations of a reaction network. Let $h:\mathcal A\to\mathbb R$ induce a regular subdivision $\Gamma_h$ of the convex hull of $\mathcal A$. A $d$-simplex of $\Gamma_h$ is positively decorated by $C$ if the $d\times(d+1)$ submatrix $C_\Delta$ of $C$ on its vertices has rank $d$ and its kernel is spanned by a vector with all coordinates positive; equivalently, the signed maximal minors $(-1)^i\det C_\Delta^{(i)}$, $i=0,\dots,d$, obtained by deleting column $i$, are all nonzero and of the same sign.

**Theorem (Bihan, Dickenstein and Giaroli, 2020).** Under the hypotheses above, if $\Gamma_h$ contains $N$ positively decorated $d$-simplices, then for all sufficiently small $t>0$ the deformed system with coefficients $c_{i,a}t^{h(a)}$ has at least $N$ nondegenerate solutions in $(0,\infty)^d$:

$$
\#\bigl\{x\in(0,\infty)^d:\ \textstyle\sum_{a\in\mathcal A}c_{i,a}t^{h(a)}x^{a}=0,\ i=1,\dots,d\bigr\}\ \ge\ N\qquad(0<t<t_0).
$$

Applied to reaction networks after reduction to a sparse system, the scaling of coefficients becomes an explicit open region of rate constants with at least $N$ positive steady states; for the $n$-site sequential phosphorylation network this gives explicit regions with $n+1$ positive steady states for $n$ even and $n$ for $n$ odd.

## Depends on

None.

## Proof depends on

- [Duality between tropical hypersurfaces and regular Newton subdivisions](../../../../AlgebraicGeometry/nonarchimedean-geometry/tropical-geometry/duality-of-tropical-hypersurfaces-and-newton-subdivisions.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Steady-state systems as sparse polynomial systems with sign data.
2. Regular subdivisions, positively decorated simplices and Viro's patchworking.
3. Lower bound on positive roots after toric deformation of coefficients.
4. Application to multisite phosphorylation multistationarity regions.

## Sources

- [F. Bihan, A. Dickenstein and M. Giaroli, *Lower bounds for positive roots and regions of multistationarity in chemical reaction networks*, Journal of Algebra 542 (2020), 367-411.](https://doi.org/10.1016/j.jalgebra.2019.10.002)
