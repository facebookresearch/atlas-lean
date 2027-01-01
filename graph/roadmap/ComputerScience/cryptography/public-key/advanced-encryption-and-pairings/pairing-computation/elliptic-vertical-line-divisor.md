# Divisor of a vertical line on a Weierstrass curve

Let $k$ be a field with algebraic closure $\bar{k}$, and let $E$ be the nonsingular projective closure of $y^2+a_1xy+a_3y=x^3+a_2x^2+a_4x+a_6$, with coefficients in $k$ and point at infinity $O=[0:1:0]$. For an affine point $C=(c,d)\in E(k)$, write $\iota(C)=(c,-d-a_1c-a_3)$. As a divisor on the curve over $\bar{k}$,

$$
\operatorname{div}(x-c)=(C)+(\iota(C))-2(O).
$$

The two positive terms give a zero of multiplicity two when $C=\iota(C)$.

## Depends on

- [Divisors on a curve](../../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/divisors-on-a-curve/curve-divisor.md)
- [Orders of vanishing and principal divisors](orders-of-vanishing-and-principal-divisors.md)

## Proof depends on

- [Order of an element at a place](../../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/place/ord.md)
- [`r + u x` has a pole of order exactly two when `u ≠ 0`](../../../../../AlgebraicGeometry/elliptic-curves/weierstrass-equations-and-coordinates/weierstrass-curves/functions-with-a-pole-of-order-at-most-three-at/valuation-at-infinity-add-mul-affine-x-e.md): with $r=-c$ and $u=1$, the function $x-c$ has order $-2$ at $O$.

## Sources

- S. D. Galbraith, Mathematics of Public Key Cryptography, Cambridge University Press (2012), doi:10.1017/CBO9781139012843; author’s version 2.0 (October 31, 2018), Lemma 7.7.10, pp. 136–137.
