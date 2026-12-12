# When a first-kind Dickson polynomial permutes a finite field

Let $q$ be a prime power, $a\in\mathbb F_q$ and $n\ge1$. Take $D_n(X;a)$ of the **first** kind, with initial terms $2,X$ and recurrence $D_{n+2}=XD_{n+1}-aD_n$. The input of the function is $X$; the parameter $a$ is fixed.

At $a=0$ the positive-index first- and second-kind polynomials agree: both are $X^n$. Thus $D_n(X;0)$ permutes $\mathbb F_q$ exactly when $\gcd(n,q-1)=1$. At nonzero parameter the criterion is different:

$$a\ne0\quad\Longrightarrow\quad\bigl(D_n(X;a)\text{ permutes }\mathbb F_q\ \Longleftrightarrow\ \gcd(n,q^2-1)=1\bigr).$$

The conclusion is bijectivity of the value map on $\mathbb F_q$, not the existence of a compositional inverse in the polynomial ring.

## Depends on

- [Dickson polynomials with a kind and a parameter](recurrence.md)
- [The second kind at parameter zero gives the monomials](zero-parameter.md), for the second-kind monomial in the zero-parameter comparison.
- [Permutation polynomial over a finite field](../../../FieldTheory/finite-fields/permutation-polynomials/is-permutation-polynomial.md)
- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)

## Proof depends on

- [Monomial permutation polynomials of a finite field](../../../FieldTheory/finite-fields/permutation-polynomials/is-permutation-polynomial-x-pow-iff-copr.md)
- [Dickson polynomials with a kind and a parameter](recurrence.md), at parameter zero both recurrences multiply the preceding positive-index term by $X$.
- [The value set of a first-kind Dickson polynomial at parameter one](image-at-parameter-one.md), for the parameter-one case only.

For arbitrary nonzero $a$ the requisite input is the classical first-kind permutation theorem recalled by Cheng, not a reduction of every parameter to one.

## Expansion

Formalize the zero and nonzero parameter cases of the ordinary first-kind criterion in Cheng, §1, pp. 244–245.

## Sources

- Kaimin Cheng, [*Permutational behavior of reversed Dickson polynomials over finite fields*](https://doi.org/10.3934/Math.2017.2.244), *AIMS Mathematics* 2 (2017), 244–259, §1, pp. 244–245. The definitions and criterion used here are for the ordinary polynomials in the introduction, before the variables are exchanged.
- Antonia W. Bluher, [*Permutation properties of Dickson and Chebyshev polynomials with connections to number theory*](https://arxiv.org/pdf/1707.06877v2), arXiv:1707.06877v2 (31 January 2018), §2, p. 6, immediately after Proposition 2.4, for Dickson’s criterion at parameter one only. Published in *Finite Fields and Their Applications* 76 (2021), article 101899.
