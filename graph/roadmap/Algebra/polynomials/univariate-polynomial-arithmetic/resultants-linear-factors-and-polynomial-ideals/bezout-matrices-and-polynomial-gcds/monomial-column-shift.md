# How a column dependence propagates in a monomial Bézout stack

Let $K$ be a field of characteristic zero, $P(t)=\sum_{i=0}^n p_i t^i\in K[t]$ with $n\ge 1$
and $p_n\ne 0$, and $Q_1,\ldots,Q_r\in K[t]$ of degree at most $n$, where $r\ge 1$.
Stack $B(P,Q_1),\ldots,B(P,Q_r)$ vertically in the basis $1,t,\ldots,t^{n-1}$.
Number the columns $c_1,\ldots,c_n$ from left to right.

Read each block of a column as the coefficients in increasing order of a polynomial of
degree less than $n$. Let $T$ act on each block by multiplying that polynomial by $t$
and taking the remainder upon division by $P$. Then

$$
c_i=T c_{i+1}+\frac{p_i}{p_n}c_n\qquad(1\le i<n).
$$

For $1\le i\le n$ put $W_i=\operatorname{span}_K\{c_{i+1},\ldots,c_n\}$, with
$W_n=\{0\}$. If $c_i\in W_i$, then $T(W_i)\subseteq W_i$ and every column of the stack
belongs to $W_i$. In particular, if the last column is zero then the entire stack is zero.

## Depends on

- [Field](../../../../rings-and-fields/field.md)
- [Polynomials in one variable](../../polynomial-ring.md)
- [Bézout matrix of two polynomials in a chosen basis](definition.md)
- [Degree gives Euclidean division over a field](../../euclidean-division-over-a-field.md)
- [Span of a set of vectors](../../../../../LinearAlgebra/bases-and-dimension/span.md)

## Proof depends on

- [Power basis of a polynomial quotient over a field](../../power-basis-of-a-polynomial-quotient.md)
- [Linear map](../../../../modules/linear-map.md)

## Expansion

Identify each column block with the coefficient of the corresponding power of $x$ in the
Cayley quotient. Separate the comparison at $x^n$ from those at $x^i$ for $1\le i<n$,
then establish invariance of the span and propagate the dependence toward the first column.

## Sources

The shift identity and propagation statement are derived here. The [Bézout matrix definition](definition.md)
fixes the sign of the quotient and the order of the two variables.
