# Primitive 1-normal elements for the exceptional pairs of the sieve

For a prime $q$ let $\mathbb F_q=\mathbb Z/q\mathbb Z$, and let

$$
\mathbb F_4=\mathbb F_2[w]/(w^2+w+1),\quad \mathbb F_8=\mathbb F_2[w]/(w^3+w+1),\quad \mathbb F_9=\mathbb F_3[w]/(w^2+1),
$$

$$
\mathbb F_{16}=\mathbb F_2[w]/(w^4+w+1),\quad \mathbb F_{25}=\mathbb F_5[w]/(w^2+2),
$$

where $w$ also denotes its class. For each row of the table below, let $g\in\mathbb F_q[X]$ be the monic polynomial of degree $n$ in that row, $K=\mathbb F_q[X]/(g)$, and $x\in K$ the class of $X$. Then:

1. $g$ is irreducible, so $K$ is a field with $q^n$ elements;
2. $x$ has multiplicative order $q^n-1$;
3. the [Frobenius annihilator](frobenius-annihilator.md) of $x$ over $\mathbb F_q$ is $(X^n-1)/(X-a)$ for the element $a\in\mathbb F_q$ in that row. So $x,x^q,\dots,x^{q^{n-1}}$ span a subspace of $K$ of dimension $n-1$ over $\mathbb F_q$.

The rows are the 19 pairs $(q,n)$ that the [joint sieve](primitive-hyperplane-sieve.md) leaves out.

| $n$ | $q$ | $g$ | $a$ | primes dividing $q^n-1$ |
| --- | --- | --- | --- | --- |
| 3 | 4 | $X^{3}+X^{2}+X+w$ | $w$ | $3, 7$ |
| 3 | 7 | $X^{3}+3X+2$ | $1$ | $2, 3, 19$ |
| 3 | 16 | $X^{3}+wX+w$ | $1$ | $3, 5, 7, 13$ |
| 3 | 25 | $X^{3}+X+(w+1)$ | $1$ | $2, 3, 7, 31$ |
| 4 | 2 | $X^{4}+X+1$ | $1$ | $3, 5$ |
| 4 | 3 | $X^{4}+X+2$ | $1$ | $2, 5$ |
| 4 | 5 | $X^{4}+X^{3}+2X^{2}+2$ | $2$ | $2, 3, 13$ |
| 4 | 8 | $X^{4}+w^{2}X+w$ | $1$ | $3, 5, 7, 13$ |
| 4 | 9 | $X^{4}+X+(w+1)$ | $1$ | $2, 5, 41$ |
| 4 | 13 | $X^{4}+2X^{3}+9X^{2}+7$ | $5$ | $2, 3, 5, 7, 17$ |
| 4 | 17 | $X^{4}+6X^{3}+3$ | $13$ | $2, 3, 5, 29$ |
| 6 | 2 | $X^{6}+X+1$ | $1$ | $3, 7$ |
| 6 | 3 | $X^{6}+X^{5}+2$ | $2$ | $2, 7, 13$ |
| 6 | 4 | $X^{6}+X^{5}+(w+1)X+w$ | $(w+1)$ | $3, 5, 7, 13$ |
| 6 | 5 | $X^{6}+X+2$ | $1$ | $2, 3, 7, 31$ |
| 6 | 7 | $X^{6}+X^{5}+3X^{3}+5$ | $6$ | $2, 3, 19, 43$ |
| 8 | 2 | $X^{8}+X^{6}+X^{5}+X^{4}+1$ | $1$ | $3, 5, 17$ |
| 8 | 3 | $X^{8}+X^{5}+2$ | $1$ | $2, 5, 41$ |
| 12 | 2 | $X^{12}+X^{10}+X^{5}+X^{4}+1$ | $1$ | $3, 5, 7, 13$ |

## Depends on

- [Quotient rings](../../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Order of a group element](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Frobenius annihilators and the dimension of a conjugate span](frobenius-annihilator.md)

## Proof depends on

- [Powers equal to the identity](../../../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md), for the order test
- [Lagrange's theorem](../../../../../GroupTheory/group-basics/lagrange-theorem.md), for item 1
- [Frobenius annihilators and the dimension of a conjugate span](frobenius-annihilator.md), for item 3

## Expansion

The proof is a finite computation for each row. No further steps need pages.

## Sources

The table and its check are derived here.
