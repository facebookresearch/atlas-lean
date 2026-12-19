# Inclusion of inverse-pair images detects divisibility

Let $K$ be an algebraic closure of a finite field of characteristic $p$. For each positive integer $d$ prime to $p$, put $H_d=\{u+u^{-1}:u\in K^\times,\ u^d=1\}$. For any two such indices $k,d$,

$$
H_k\subseteq H_d\quad\Longleftrightarrow\quad k\mid d,
\qquad
H_k=H_d\quad\Longleftrightarrow\quad k=d.
$$

The inclusion need not be strict.

## Depends on

- [Inverse-pair images of roots of unity](inverse-pair-images.md)
- [Characteristic of a field](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) for the restriction on both indices.

## Proof depends on

- [Primitive roots of unity in an algebraic closure](../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extensions-over-separably-closed-field/roots-of-unity-in-separably-closed-fields/algebraic-closure.md) for a root of order $k$.
- [When two inverse pairs have the same sum](inverse-pair-fibres.md) to identify the possible representatives of its image in $H_d$.
- [Powers equal to the identity and divisibility by the order](../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md) for the exponents of a root and its inverse.

## Sources

- Antonia W. Bluher, [*Permutation properties of Dickson and Chebyshev polynomials with connections to number theory*](https://arxiv.org/pdf/1707.06877v3), *Finite Fields and Their Applications* 76 (2021), arXiv:1707.06877v3, §2, pp. 4–5, (9), (10) and (12).
