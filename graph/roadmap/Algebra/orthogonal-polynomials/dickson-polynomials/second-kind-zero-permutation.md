# Permutation by a second-kind Dickson polynomial at parameter zero

Let $E_n(X;0)$ denote the second-kind Dickson polynomial of index $n\ge 1$ with parameter zero over the finite field $\mathbb F_q$. Its value map is bijective exactly when $n$ is coprime to $q-1$.

## Depends on

- [Dickson polynomials with a kind and a parameter](recurrence.md)
- [The second kind at parameter zero gives the monomials](zero-parameter.md), identifying the polynomial in the criterion with $X^n$.
- [Permutation polynomial over a finite field](../../../FieldTheory/finite-fields/polynomials-over-finite-fields/permutation-polynomials/is-permutation-polynomial.md)
- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)

## Proof depends on

- [The second kind at parameter zero gives the monomials](zero-parameter.md)
- [Monomial permutation polynomials of a finite field](../../../FieldTheory/finite-fields/polynomials-over-finite-fields/permutation-polynomials/is-permutation-polynomial-x-pow-iff-copr.md), applied after substituting $E_n(X;0)=X^n$.

## Expansion

Formalize the specialization of Vishwakarma–Singh, Lemma 2 (p. 3), to the second-kind polynomial at parameter zero via its monomial identity.

## Sources

- R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Theorem 7.8, as recalled in Chandan Kumar Vishwakarma and Rajesh P. Singh, [*A Congruence Identity on Ordered Partitions Using Permutation Polynomials*](https://math.colgate.edu/~integers/y12/y12.pdf), *INTEGERS* 24 (2024), A12, Lemma 2, p. 3, for the permutation criterion for monomials $X^n$ over $\mathbb F_q$. The statement for $E_n(X;0)$ is derived here from that criterion and the parameter-zero identity $E_n(X;0)=X^n$ linked above; the lemma says nothing about Dickson polynomials.
