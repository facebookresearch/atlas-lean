# Two inverse-pair images cover the finite field

Let $q$ be a prime power. View $\mathbb F_q$ as a subfield of its algebraic closure $K$. For $d=q-1$ and $d=q+1$, write $H_d=\{u+u^{-1}:u\in K^\times,\ u^d=1\}$. Then

$$
H_{q-1}\cup H_{q+1}=\mathbb F_q,
\qquad H_{q-1}\cap H_{q+1}=\{2,-2\}.
$$

In characteristic two the intersection is the singleton $\{0\}$.

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Every field has an algebraic closure](../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- [Inverse-pair images of roots of unity](inverse-pair-images.md)

## Proof depends on

- [Algebraic closedness](../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md) for a root $u$ of $X^2-aX+1$ when $a\in\mathbb F_q$.
- [Finitely many algebraic elements generate a finite extension](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/finitely-generated-algebraic-extension-is-finite.md) for working in $\mathbb F_q(u)$.
- [The fixed field of the $q$-th power map](../../../FieldTheory/finite-fields/structure-of-finite-fields/frobenius-is-an-automorphism.md) to test whether $u+u^{-1}$ lies in $\mathbb F_q$.
- [When two inverse pairs have the same sum](inverse-pair-fibres.md) to compare $u$ with $u^q$.
- [Intersections of inverse-pair images](inverse-pair-intersection.md) with indices $q-1$ and $q+1$.

## Sources

- Antonia W. Bluher, [*Permutation properties of Dickson and Chebyshev polynomials with connections to number theory*](https://arxiv.org/pdf/1707.06877v3), *Finite Fields and Their Applications* 76 (2021), arXiv:1707.06877v3, §2, p. 5, Lemma 2.1 and its proof.
