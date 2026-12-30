# A joint sieve for primitive elements with a prescribed Frobenius annihilator

Let $q$ be a prime power, $n\ge 3$ an integer and $F=\mathbb F_q\subset E=\mathbb F_{q^n}$. Put

$$
Q=\frac{q^n-1}{q-1},\qquad D=\frac{X^n-1}{X-1}\in F[X].
$$

Let $L$ be the set of prime divisors of $Q$. For $n\ge 4$ let $R$ be the set of distinct monic irreducible factors of $D$ over $F$; for $n=3$ take $R=\varnothing$.
Choose $S\subseteq L$ and $T\subseteq R$. Write $A=2^{|S|}$, $B=2^{|T|}$ and

$$
\begin{aligned}
\delta &= 1-\sum_{\ell\in L\setminus S}\frac1\ell-\sum_{P\in R\setminus T}q^{-\deg P},\\
u &= \sum_{\ell\in L\setminus S}(1-1/\ell),\qquad
v = \sum_{P\in R\setminus T}(1-q^{-\deg P}).
\end{aligned}
$$

Empty sums are zero. Suppose

$$
\delta>0,\qquad \delta(q^{n-1}-1)>B\big((A-1)(\delta+v)+Au\big)q^{n/2}.
$$

Then there exists $x\in E^\times$ of order $q^n-1$ whose Frobenius annihilator is exactly $D$: for every $f=\sum_i f_i X^i\in F[X]$,

$$
\sum_i f_i x^{q^i}=0\quad\Longleftrightarrow\quad D\mid f.
$$

For every pair $(q,n)$ outside the following table, some choice of $S,T$ satisfies the two inequalities. For the 19 pairs in the table, the separate checks establish that a single element has multiplicative order $q^n-1$ and conjugate-span dimension $n-1$ over $F$. They do not prescribe its Frobenius annihilator.

| $n$ | $q$ |
| --- | --- |
| 3 | 4, 7, 16, 25 |
| 4 | 2, 3, 5, 8, 9, 13, 17 |
| 6 | 2, 3, 4, 5, 7 |
| 8 | 2, 3 |
| 12 | 2 |

## Depends on

- [Finite fields](../../../finite-field-existence.md)
- [Order of a group element](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Frobenius annihilators](frobenius-annihilator.md)
- [Prime numbers](../../../../../NumberTheory/primes-primality/prime-number.md)
- [Unique factorization in polynomial rings](../../../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/polynomial-ring-over-a-ufd-is-a-ufd.md)

## Proof depends on

- [Character sums with selected factors excluded](hyperplane-character-bound.md)
- [No primitive element lies on a Frobenius-stable line](cyclic-group-of-frobenius-stable-lines.md), for $n=3$
- [Cyclicity of the multiplicative group](../../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md) and [powers equal to the identity](../../../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md)
- [Chinese remainder theorem](../../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md), for lifting a generator modulo $F^\times$
- [Separability and the formal derivative](../../../../extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/separability-and-the-formal-derivative.md)
- [Degrees of irreducible factors of $X^{q^j}-X$](../../../structure-of-finite-fields/irreducible-divides-x-pow-q-pow-n-sub-x-iff.md)

## Expansion

Separate the count modulo base-field scalars, the cost of each omitted test, and the numerical range check. For $p=\operatorname{char} F$ distinguish $p\nmid n$ from $p\mid n$ when counting distinct factors of $D$: in the latter case $X-1$ still divides $D$.

## Sources

Derived here, with the order and annihilator conventions of the linked ATLAS pages. The numerical criterion and the table belong to this sieve.
