# Frobenius powers from multiplying a Dickson index

Let $F$ be a field of characteristic $p>0$, and let $D_j\in F[X]$ be the first-kind Dickson polynomial of index $j$ at parameter one. Let $k\ge1$ and $r\ge0$ be integers. Composing $D_k$ with $r$ successive copies of the prime-index polynomial $D_p=X^p$ gives the polynomial with index $kp^r$. Equivalently, in $F[X]$,

$$D_{kp^r}(X)=D_k(X)^{p^r}.$$

The right-hand side uses an ordinary polynomial power, not a power of the index $k$. For $r=0$ there is no composition step.

## Depends on

- [Dickson polynomials with a kind and a parameter](recurrence.md)
- [Composition multiplies the indices at parameter one](composition.md), for multiplication of indices by composition at parameter one.
- [The first-kind Dickson polynomial of prime index in matching characteristic](prime-characteristic.md), for the identity of the prime-index member with $X^p$.
- [Field](../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Composition multiplies the indices at parameter one](composition.md)
- [The first-kind Dickson polynomial of prime index in matching characteristic](prime-characteristic.md)

Applying the index-composition identity with outer index $p$ changes the previous polynomial to its $p$th power; iterate this step $r$ times.

## Expansion

Formalize the prime-power index identity in Bluher, *A new identity of Dickson polynomials*, §2, equation (6) (p. 4).

## Sources

- Antonia W. Bluher, [*A new identity of Dickson polynomials*](https://arxiv.org/pdf/1610.05853v4), arXiv:1610.05853v4 (5 March 2022), §2, p. 4, equation (6). Published in *Finite Fields and Their Applications* 80 (2022), article 102012.
