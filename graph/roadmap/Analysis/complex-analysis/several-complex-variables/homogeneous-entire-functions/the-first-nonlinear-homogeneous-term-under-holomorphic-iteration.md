# The first nonlinear homogeneous term under holomorphic iteration

Consider the Taylor expansion at $0$ of a holomorphic map $f$ in $n$ complex variables with values in $\mathbb C^n$. Suppose its constant term is zero, its linear term is $z$, and its terms of degrees $2,\ldots,k-1$ vanish, where $k\ge2$. Denote its degree-$k$ term by $P_k$, a vector of homogeneous polynomials. For every integer $j\ge1$, the Taylor expansion at $0$ of the $j$-fold composition $f^{\circ j}$ has the form

$$f^{\circ j}(z)=z+jP_k(z)+\text{terms of total degree greater than }k.$$

The equality describes the Taylor terms through degree $k$. It does not require one neighborhood on which all the iterates are defined.

## Depends on

- [Holomorphic Germs At](../rings-of-convergent-power-series/holomorphic-germs-at.md): work at the origin, component by component; each fixed finite composition is defined near the fixed point.
- [Taylor Homogeneous Part](../rings-of-convergent-power-series/taylor-homogeneous-part.md): the degree is total degree across all source coordinates, not the exponent of one chosen variable.

## Proof depends on

- [Holomorphic maps of several complex variables are analytic](../holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md): each component of the holomorphic germ is analytic near zero, so the convergent Taylor expansion and product rules below apply.
- [Eventually has Sum taylor Coeff](../rings-of-convergent-power-series/eventually-has-sum-taylor-coeff.md): group the convergent Taylor expansion of each component by total degree.
- [Taylor Series mul](../rings-of-convergent-power-series/taylor-series-mul.md): expand a degree-$k$ monomial after substituting a map whose linear term is the identity and whose first correction has degree at least $k$. Using a correction in even one factor raises the degree to at least $2k-1>k$. Higher-degree monomials cannot contribute through degree $k$, since all substituted coordinates have zero constant term. Thus composing once more adds $P_k$ to the current degree-$k$ term, proving the formula by induction.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=38), v4.5 (December 9, 2026), §1.5, homogeneous parts on printed p. 37 and the computation of the iterates in the proof of Theorem 1.5.1 on p. 38.
