# Normalising factor for a point sequence

Fix a Weierstrass equation for an elliptic curve $E$ over $\mathbb F_q$. Set $\phi(O)=0$ at the identity. For an affine point $R\in E(\mathbb F_q)$ of order $m>3$ with $\gcd(m,q-1)=1$, let $W_{E,R}(n)=\psi_n(R)$ be the division-polynomial value at $R$ for integer $n$. Define

$$
\phi(R)=\left(\frac{W_{E,R}(q-1)}{W_{E,R}(q-1+m)}\right)^d,\qquad m^2d\equiv 1\pmod{q-1}.
$$

Here $d$ is any integer satisfying the displayed congruence. Both terms in the ratio are nonzero.

## Depends on

- [Elliptic-curve discrete logarithm problem](../elliptic-curve-discrete-logarithm-problem.md)
- [Order of an element of a group](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [The division-polynomial triple at `(x, y)`](../../../../../AlgebraicGeometry/not-yet-classified/smul-eval.md)
- [Torsion Cardinality](../../../../../AlgebraicGeometry/not-yet-classified/smul-some-eq-zero-iff.md)

## Proof depends on

None.

## Sources

- K. E. Lauter and K. E. Stange, [*The Elliptic Curve Discrete Logarithm Problem and Equivalent Hard Problems for Elliptic Divisibility Sequences*](https://doi.org/10.1007/978-3-642-04159-4_20), SAC 2008, LNCS 5381 (2009), §3, Theorem 6, equation (3) and the convention at the identity (p. 314); §2, Theorem 2 and Definitions 2–3 (pp. 311–312) for the terms and their zeros; §4, proof of Theorem 8 (p. 317) for the exponent.
