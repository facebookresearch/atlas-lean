# When a first-kind Dickson polynomial at parameter one permutes a finite field

Let $q=p^r$ with $p$ prime and $r\ge 1$ an integer. Fix an integer $n\ge 1$. The first-kind Dickson polynomials at parameter one in $\mathbb F_q[X]$ satisfy

$$
D_0=2,\qquad D_1=X,\qquad D_{j+2}=X D_{j+1}-D_j\quad(j\ge 0).
$$

The map $x\mapsto D_n(x)$ is a bijection on $\mathbb F_q$ if and only if

$$\gcd(n,q^2-1)=1.$$

## Depends on

- [Dickson polynomials with a kind and a parameter](recurrence.md), with first kind and parameter one.
- [Permutation polynomial over a finite field](../../../FieldTheory/finite-fields/polynomials-over-finite-fields/permutation-polynomials/is-permutation-polynomial.md)
- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)

## Proof depends on

- [Inverse-pair images of roots of unity](inverse-pair-images.md) for the sets $H_d$ of sums $u+u^{-1}$ with $u^d=1$ in an algebraic closure.
- [Two inverse-pair images cover the finite field](inverse-pair-cover.md) for the union of $H_{q-1}$ and $H_{q+1}$ and their overlap.
- [The value set of a first-kind Dickson polynomial at parameter one](image-at-parameter-one.md) for the image of the whole field when both $\gcd(n,q-1)$ and $\gcd(n,q+1)$ are one.
- [Dickson polynomials commute with coefficient maps](coefficient-map.md) to extend the coefficients to the algebraic closure.
- [Evaluation on an inverse pair](inverse-pair.md) for $D_n(u+u^{-1})=u^n+(u^n)^{-1}$. Bluher’s Lemma 2.3 uses this identity to place $D_n(H_d)$ inside $H_{d/\gcd(n,d)}$ for each of $d=q-1$ and $d=q+1$.
- [An injective map from a finite set to itself is surjective](../../../SetTheory/finite-sets/injective-self-map-finite-set-surjective.md) for the restriction of a permutation to each invariant set $H_d$.
- [Inclusion of inverse-pair images detects divisibility](inverse-pair-inclusion.md) to compare $H_{d/\gcd(n,d)}$ with $H_d$ for each of the two indices.

## Sources

- Antonia W. Bluher, [*Permutation properties of Dickson and Chebyshev polynomials with connections to number theory*](https://arxiv.org/pdf/1707.06877v3), *Finite Fields and Their Applications* 76 (2021), article 101899, arXiv:1707.06877v3, §1, p. 1, for the recurrence, and §2, pp. 5–6, (12), Lemmas 2.1 and 2.3, Proposition 2.4 and the deduction immediately following it.
- Kaimin Cheng, Permutational behavior of reversed Dickson polynomials over finite fields, AIMS Mathematics 2 (2017), 244–259, §1, pp. 244–245.
