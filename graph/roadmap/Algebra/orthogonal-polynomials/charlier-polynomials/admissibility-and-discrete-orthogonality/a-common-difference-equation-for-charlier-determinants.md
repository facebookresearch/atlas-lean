# A common difference equation for Charlier determinants

Let $a\ne0$ be real and let $F=\{f_1<\cdots<f_k\}$ be a finite set of positive integers. For $m\ge0$ write

$$
c_m(x)=\sum_{j=0}^m\frac{(-a)^{m-j}}{(m-j)!}\binom{x}{j},\qquad
Q(x)=\det[c_{f_i}(x+j-1)]_{1\le i,j\le k}.
$$

For a sequence $p$ on the nonnegative integers, let $(Tp)(x)$ be the determinant with columns indexed by $j=0,\ldots,k$, first row $p(x+j)$ and remaining rows $c_{f_i}(x+j)$ in order. If $k=0$ take $Q=1$ and $T$ the identity. Suppose $Q(x)\ne0$ at every nonnegative integer.

For $x\ge0$ put

$$
B_x=-a\frac{Q(x)}{Q(x+1)},\qquad D_x=-x\frac{Q(x+1)}{Q(x)}.
$$

For a real sequence $h$ on the nonnegative integers define

$$
(L_h p)(x)=B_x p(x+1)+h_xp(x)+D_x p(x-1),
$$

omitting the last term at zero.

There exists a real sequence $h$, independent of $m$, for which

$$
L_h(Tc_m)=m\,Tc_m\qquad(m\ge0).
$$

For $m\in F$ both sides vanish.

## Depends on

- [Polynomials in one variable](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) over the reals.
- [Binomial polynomial](../../../../Combinatorics/polytopes-simplicial-complexes/ehrhart-polynomials-with-roots-on-the-canonical/binomial-polynomial.md), for the falling binomial polynomials.
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for the two shifted determinants.

## Proof depends on

- For $b_j(x)=\binom{x}{j}$ one has $b_j(x+1)-b_j(x)=b_{j-1}(x)$ with $b_{-1}=0$, and $x(b_j(x)-b_j(x-1))=j b_j(x)$ for $x\ge1$.
- Cofactor expansion along the first row and vanishing of a determinant with repeated rows.
- A square matrix with nonzero determinant has trivial kernel.

## Expansion

Check the signs and eigenvalue shift against the source. Start with $(Lp)(x)=(x+a)p(x)-ap(x+1)-xp(x-1)$, with no backward term at zero. Compare $TL$ with $L_hT$ on arbitrary sequences. The outer coefficients match; determine $h_x$ by matching the coefficient of $p(x+k)$. Show that the remaining $k$ coefficients vanish by testing on the $k$ fixed rows. This needs no nonvanishing assumption on smaller determinants.

## Sources

- Antonio J. Durán, *Exceptional Charlier and Hermite orthogonal polynomials*, Journal of Approximation Theory 182 (2014), 29–58, DOI 10.1016/j.jat.2014.03.004, for the Charlier setting. The equation here uses the unshifted row index $m$.
