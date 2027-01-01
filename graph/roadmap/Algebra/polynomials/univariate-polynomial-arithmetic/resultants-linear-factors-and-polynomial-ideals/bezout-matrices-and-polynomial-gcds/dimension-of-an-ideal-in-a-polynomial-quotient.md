# Dimension of an ideal in a polynomial quotient

Let $K$ be a field, $P\in K[t]$ of degree $n\ge1$, and $Q_1,\ldots,Q_r\in K[t]$
with $r\ge1$. Write $D$ for the monic greatest common divisor of $P,Q_1,\ldots,Q_r$
and $k=\deg D$. In $S=K[t]/(P)$ write $\overline F$ for the class of $F$.
Then the ideal $\overline Q_1 S+\cdots+\overline Q_r S$ has $K$-basis

$$
\bigl(\overline{t^j D}\bigr)_{0\le j<n-k}.
$$

Its dimension is $n-k$. If every $Q_i$ is divisible by $P$, including when
all are zero, the basis is empty. If $D=1$ the ideal is all of $S$.

## Depends on

- [Field](../../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Power basis of a polynomial quotient over a field](../../power-basis-of-a-polynomial-quotient.md)
- [Writing the gcd of a finite family as a linear combination](../../../../../RingTheory/factorization-domains/b-zout-rings-and-domains/gcd-of-a-finite-family.md), with the monic normalization in $K[t]$.
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Proof depends on

- [Writing the gcd of a finite family as a linear combination](../../../../../RingTheory/factorization-domains/b-zout-rings-and-domains/gcd-of-a-finite-family.md)
- [Degree gives Euclidean division over a field](../../euclidean-division-over-a-field.md)
- [Natural degree of a product](../../natural-degree-of-a-product/statement.md)
- [Power basis of a polynomial quotient over a field](../../power-basis-of-a-polynomial-quotient.md)

## Expansion

Formalize the basis with an empty index set when $k=n$, including the case
in which every $Q_i$ is zero.

## Sources

Derived from the finite Bézout identity and polynomial division over a field.
