# Frobenius powers from multiplying a Dickson index

Let $F$ be a field of characteristic $p>0$. For each positive integer $j$, let $D(j)=D_j\in F[X]$ be the first-kind Dickson polynomial of index $j$ at parameter one. Write $M(j)=jp$ on the positive integers. On $F[X]$ consider two self-maps: right composition $C(P)=P\circ D_p$, where $D_p=X^p$, and ordinary powering $T(P)=P^p$.

The map $D$ semiconjugates $M$ to both $C$ and $T$: for every $j\ge1$,

$$
D(M(j))=C(D_j),\qquad D(M(j))=T(D_j).
$$

For integers $k\ge1$ and $r\ge0$, the corresponding identities for the $r$-fold iterates are

$$
C^{[r]}(D_k)=D_{kp^r},\qquad T^{[r]}(D_k)=D_{kp^r}=D_k^{p^r}.
$$

For $r=0$ both iterates are the identity on $F[X]$ and $p^0=1$.

## Depends on

- [Dickson polynomials with a kind and a parameter](recurrence.md)
- [Field](../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Characteristic of a field](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Substitution of one univariate polynomial into another](../../polynomials/univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/composition.md)
- [Definition of iteration of a self-map](../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/iteration-of-a-self-map/definition-of-iteration-of-a-self-map.md)
- [Definition of semiconjugacy of self-maps](../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/semiconjugacy-of-self-maps/definition-of-semiconjugacy-of-self-maps.md)
- [The first-kind Dickson polynomial of prime index in matching characteristic](prime-characteristic.md), for the stated identity $D_p=X^p$.

## Proof depends on

- [A positive characteristic of an integral domain is prime](../../rings-and-fields/integral-domains-and-fields-of-fractions/characteristic-of-an-integral-domain.md)
- [Composition multiplies the indices at parameter one](composition.md)
- [The first-kind Dickson polynomial of prime index in matching characteristic](prime-characteristic.md)
- [Commutation of first-kind Dickson polynomials under composition](commuting-dickson-substitutions.md)
- [Substitution into a power of $X$](substitution-into-a-power-of-x.md)
- [Semiconjugacy passes to iterates](semiconjugacy-of-iterates.md)
- [Iterating right multiplication](iterated-right-multiplication.md), for the index map.
- [Iterating a power map on a monoid](iterated-power-map.md), for the polynomial power map.

## Sources

- Antonia W. Bluher, [*A new identity of Dickson polynomials*](https://arxiv.org/pdf/1610.05853v4), arXiv:1610.05853v4 (5 March 2022), notation on p. 3 (positive index and characteristic in §2), §2, p. 4 (the inverse-pair normalization and equation (6) for the polynomial power). Equation (6) does not state the iterated-composition formulation separately.
- Antonia W. Bluher, [*A new identity of Dickson polynomials*](https://doi.org/10.1016/j.ffa.2022.102012), *Finite Fields and Their Applications* 80 (2022), article 102012 (not read; unverified).
