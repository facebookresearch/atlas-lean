# Normalisation under scalar multiplication

Let $E$ be an elliptic curve in Weierstrass form over $\mathbb F_q$. Let $P\in E(\mathbb F_q)$ have order $m>3$ coprime to $q-1$. For every integer $n$ coprime to $m$, the normalising factor $\phi$ and the division-polynomial sequence $W_{E,P}(n)=\psi_n(P)$ satisfy

$$
\phi([n]P)=\phi(P)^{n^2}W_{E,P}(n).
$$

For prime $m$ the identity holds for every integer $n$, with $\phi(O)=0$. In that case the sequence $n\mapsto\phi([n]P)$ is perfectly periodic: its least positive period and first positive zero index are both $m$.

## Depends on

- [Normalising factor for a point sequence](eds-normalising-factor.md)
- [Elliptic-curve discrete logarithm problem](../elliptic-curve-discrete-logarithm-problem.md)
- [Order of an element of a group](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [The division-polynomial triple at `(x, y)`](../../../../../AlgebraicGeometry/not-yet-classified/smul-eval.md)

## Proof depends on

- [Torsion Cardinality](../../../../../AlgebraicGeometry/not-yet-classified/smul-some-eq-zero-iff.md)
- [Every element of a field with $q$ elements satisfies $a^q = a$](../../../../../FieldTheory/finite-fields/structure-of-finite-fields/every-element-is-a-root-of-x-pow-q-sub-x.md)
- [Division-polynomial values at a multiple of the point](division-polynomial-values-at-a-multiple.md)

## Sources

- K. E. Lauter and K. E. Stange, [*The Elliptic Curve Discrete Logarithm Problem and Equivalent Hard Problems for Elliptic Divisibility Sequences*](https://doi.org/10.1007/978-3-642-04159-4_20), SAC 2008, LNCS 5381 (2009), §3, Theorem 6, equation (4) and the rank-one proof (p. 314); Definition 4 (p. 313) for perfect periodicity.
