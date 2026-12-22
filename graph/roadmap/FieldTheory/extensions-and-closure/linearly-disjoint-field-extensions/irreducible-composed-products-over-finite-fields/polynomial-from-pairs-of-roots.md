# The composed product formed from pairs of roots

Fix a diamond product on a nonempty Frobenius-stable set $G\subseteq\overline{\mathbb F}_q$. Let $f,g\in\mathbb F_q[X]$ be monic of positive degrees $m,n$, respectively, with every root in $G$. List the roots of $f$ as $a_1,\ldots,a_m$ and those of $g$ as $b_1,\ldots,b_n$, repeating each root according to its multiplicity. Their **composed product** is the monic polynomial

$$(f\diamond g)(X)=\prod_{i=1}^{m}\prod_{j=1}^{n}\bigl(X-(a_i\diamond b_j)\bigr).$$

Each pair of indices contributes a factor, even when different pairs yield the same value. The degree is $mn$.

## Depends on

- [Frobenius-compatible operations on a set of roots](frobenius-compatible-operations.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Every polynomial over a field has a splitting field](../../normal-extensions-and-splitting-fields/splitting-field-existence.md)

## Proof depends on

None; this is a definition.

## Expansion

Define the indexed product of linear factors from Munemasa–Nakamura, §1, pp. 1–2; keep repetitions and use equation (1) to descend its coefficients to the base field.

## Related results

- [Polynomial evaluation commutes with the Frobenius power](../../../finite-fields/polynomials-over-finite-fields/aeval-pow-card-eq-pow-card.md)
- [The $q$-th power map is an automorphism fixing exactly $\mathbb{F}_q$](../../../finite-fields/structure-of-finite-fields/frobenius-is-an-automorphism.md)

## Sources

- A. Munemasa and H. Nakamura, *A Note on the Brawley–Carlitz Theorem on Irreducibility of Composed Products of Polynomials over Finite Fields*, in *Arithmetic of Finite Fields* (WAIFI 2016), Lecture Notes in Computer Science 10064, Springer, pp. 84–92, §1, the displayed definition of the composed product before Theorem 1.1 (not read; unverified).
- A. Munemasa and H. Nakamura, [*A Note on the Brawley–Carlitz Theorem on Irreducibility of Composed Products of Polynomials over Finite Fields*](https://arxiv.org/pdf/1602.02361v1), arXiv:1602.02361v1 (7 February 2016), §1, pp. 1–2, the root sets and displayed definition of the Brawley–Carlitz composed product before Theorem 1.1.
