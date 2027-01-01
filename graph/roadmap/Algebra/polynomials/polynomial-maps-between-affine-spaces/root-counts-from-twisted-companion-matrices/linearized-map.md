# The linear map of a $\sigma$-linearized polynomial

Let $q$ be a prime power, $n\ge 1$ and $E=\mathbb F_{q^n}$. Fix an automorphism $\sigma$ of $E$ with fixed field $\mathbb F_q$. Write $\sigma^i$ for its $i$-fold iterate, starting with the identity at $i=0$.

Take coefficients $a_0,\ldots,a_d\in E$ with $d\ge 1$ and $a_0a_d\ne 0$. The $\sigma$-linearized polynomial of $\sigma$-degree $d$ with these coefficients acts on $E$ by the $\mathbb F_q$-linear map

$$
L:E\longrightarrow E,\qquad x\longmapsto \sum_{i=0}^d a_i\sigma^i(x).
$$

The degree refers to the largest index with nonzero coefficient. The kernel refers to the map on $E$, so its dimension (the nullity of $L$) is taken over $\mathbb F_q$.

## Depends on

- [Finite fields](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Fixed subfield](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixed-field-of-automorphisms.md)
- [Linear map](../../../modules/linear-map.md)

## Proof depends on

None beyond the field operations and the action of $\sigma$ fixing the base field.

## Sources

- Gary McGuire and John Sheekey, [*A Characterization of the Number of Roots of Linearized and Projective Polynomials in the Field of Coefficients*](https://arxiv.org/pdf/1806.05853v2), *Finite Fields and Their Applications* (2019). In arXiv:1806.05853v2, §2, p. 3, and §2.1, equation (1) and the two paragraphs following it, p. 4.
