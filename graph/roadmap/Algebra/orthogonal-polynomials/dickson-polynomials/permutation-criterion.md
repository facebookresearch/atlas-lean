# When a first-kind Dickson polynomial at parameter one permutes a finite field

Let $q$ be a prime power and $n\ge 1$. Write $D_n$ for the first-kind Dickson polynomial at parameter one, with $D_0=2$, $D_1=X$ and $D_{j+2}=X D_{j+1}-D_j$. Then the map $x\mapsto D_n(x)$ is a bijection on $\mathbb F_q$ if and only if

$$\gcd(n,q^2-1)=1.$$

## Depends on

- [Dickson polynomials with a kind and a parameter](recurrence.md), with first kind and parameter one.
- [Permutation polynomial over a finite field](../../../FieldTheory/finite-fields/polynomials-over-finite-fields/permutation-polynomials/is-permutation-polynomial.md)
- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)

## Proof depends on

- [The value set of a first-kind Dickson polynomial at parameter one](image-at-parameter-one.md), for the images arising from the roots of unity of orders $q-1$ and $q+1$.

Bluher compares these images with the two sets covering the field in Lemma 2.1. By equation (12), the inverse-pair image for a divisor of $q-1$ or $q+1$ is the full corresponding set only when its order is unchanged.

## Expansion

Formalize the permutation criterion deduced immediately after Bluher’s Proposition 2.4 using Lemma 2.1 and equation (12) (§2, pp. 5–6).

## Sources

- Antonia W. Bluher, [*Permutation properties of Dickson and Chebyshev polynomials with connections to number theory*](https://arxiv.org/pdf/1707.06877v2), arXiv:1707.06877v2 (31 January 2018), §2, Lemma 2.1, (12), and the deduction immediately following Proposition 2.4, pp. 5–6. Published in *Finite Fields and Their Applications* 76 (2021), article 101899.
- Kaimin Cheng, Permutational behavior of reversed Dickson polynomials over finite fields, AIMS Mathematics 2 (2017), 244–259, §1, pp. 244–245.
