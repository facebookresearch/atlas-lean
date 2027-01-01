# The value set of a first-kind Dickson polynomial at parameter one

Let $q$ be a prime power and $n\ge1$. Write $D_n$ for the first-kind Dickson polynomial at parameter one, reduced from $\mathbb Z[X]$ to $\mathbb F_q[X]$. To evaluate the same polynomial on inverse pairs in an algebraic closure, send its coefficients along $\mathbb F_q\hookrightarrow\overline{\mathbb F}_q$; then $D_n(u+u^{-1})=u^n+u^{-n}$ for $u\ne0$.

For a positive divisor $d$ of $q^2-1$, set $H_d=\{u+u^{-1}:u\in\overline{\mathbb F}_q,\ u^d=1\}$. Put $r=\gcd(n,q-1)$ and $s=\gcd(n,q+1)$. The image of the polynomial on the base field is

$$D_n(\mathbb F_q)=H_{(q-1)/r}\ \cup\ H_{(q+1)/s}.$$

This is a union of sets, not a disjoint union.

## Depends on

- [Dickson polynomials with a kind and a parameter](recurrence.md)
- [Dickson polynomials commute with coefficient maps](coefficient-map.md), to identify the polynomial after reduction and extension of coefficients.
- [Evaluating a first-kind Dickson polynomial on an inverse pair](inverse-pair.md), for its action on the inverse pairs that define the two image sets.
- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [A finite field as two inverse-pair images](finite-field-inverse-pair-images.md)
- [The Dickson image of an inverse-pair set](dickson-image-of-inverse-pair-set.md)

## Proof depends on

- [Evaluating a first-kind Dickson polynomial on an inverse pair](inverse-pair.md)
- [Dickson polynomials commute with coefficient maps](coefficient-map.md)

Bluher’s Lemmas 2.1–2.3 identify the base field with the union of two inverse-pair images and compute the power map on the corresponding cyclic groups of roots of unity.
- [A finite field as two inverse-pair images](finite-field-inverse-pair-images.md)
- [The Dickson image of an inverse-pair set](dickson-image-of-inverse-pair-set.md)

## Sources

- Antonia W. Bluher, [*Permutation properties of Dickson and Chebyshev polynomials with connections to number theory*](https://arxiv.org/pdf/1707.06877v2), arXiv:1707.06877v2 (31 January 2018), §1, p. 1, and §2, Lemmas 2.1–2.3 and Proposition 2.4, pp. 5–6. Published in *Finite Fields and Their Applications* 76 (2021), article 101899.
