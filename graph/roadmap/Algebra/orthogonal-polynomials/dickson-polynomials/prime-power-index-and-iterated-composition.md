# Frobenius powers from multiplying a Dickson index

Let $F$ be a field of characteristic $p>0$, and let $D_j\in F[X]$ be the first-kind Dickson polynomial of index $j$ at parameter one. Let $k\ge1$ and $r\ge0$ be integers. Composing $D_k$ with $r$ successive copies of the prime-index polynomial $D_p=X^p$ gives the polynomial with index $kp^r$. Equivalently, in $F[X]$,

$$D_{kp^r}(X)=D_k(X)^{p^r}.$$

The right-hand side uses an ordinary polynomial power, not a power of the index $k$. For $r=0$ there is no composition step.

## Depends on

- [Dickson polynomials with a kind and a parameter](recurrence.md)
- [Field](../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Characteristic of a field](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Substitution of one univariate polynomial into another](../../polynomials/univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/composition.md)
- [Definition of iteration of a self-map](../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/iteration-of-a-self-map/definition-of-iteration-of-a-self-map.md)
- [The first-kind Dickson polynomial of prime index in matching characteristic](prime-characteristic.md), for the stated identity $D_p=X^p$.

## Proof depends on

- [A positive characteristic of an integral domain is prime](../../rings-and-fields/integral-domains-and-fields-of-fractions/characteristic-of-an-integral-domain.md)
- [Composition multiplies the indices at parameter one](composition.md), for the index after one substitution.
- [The first-kind Dickson polynomial of prime index in matching characteristic](prime-characteristic.md)
- [Commutation of first-kind Dickson polynomials under composition](commuting-dickson-substitutions.md), to put $D_p$ on the outside.
- [Substitution into a power of $X$](substitution-into-a-power-of-x.md), for substitution into $X^p$.
- [Semiconjugacy passes to iterates](semiconjugacy-of-iterates.md), to pass from one step to repeated steps.
- [Iterating right multiplication](iterated-right-multiplication.md), for the index map.
- [Iterating a power map on a monoid](iterated-power-map.md), for the polynomial power map.

## Expansion

Separate the iteration of right composition by $D_p$ from the iteration of the ordinary $p$-th power map. For each operation, record how the map $j\mapsto D_j$ intertwines it with right multiplication by $p$ on indices. Include the identity step at $r=0$.

## Sources

- Antonia W. Bluher, [*A new identity of Dickson polynomials*](https://arxiv.org/pdf/1610.05853v4), arXiv:1610.05853v4 (5 March 2022), notation on p. 3 (positive index and characteristic in §2), §2, p. 4 (the inverse-pair normalization and equation (6) for the polynomial power). Equation (6) does not state the iterated-composition formulation separately.
- Antonia W. Bluher, [*A new identity of Dickson polynomials*](https://doi.org/10.1016/j.ffa.2022.102012), *Finite Fields and Their Applications* 80 (2022), article 102012 (not read; unverified).
