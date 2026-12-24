# Frobenius annihilators and the dimension of a conjugate span

Let $q$ be a prime power, $n\ge 1$ an integer, $F=\mathbb F_q$ and $E=\mathbb F_{q^n}$ containing $F$.
Write $\sigma(x)=x^q$ on $E$. For $f=\sum_i f_i X^i\in F[X]$, put

$$
f(\sigma)x=\sum_i f_i x^{q^i}.
$$

For every $x\in E$ there is a unique monic polynomial $m_x\in F[X]$ such that, for all $f\in F[X]$,

$$
f(\sigma)x=0\quad\Longleftrightarrow\quad m_x\mid f.
$$

This **Frobenius annihilator** divides $X^n-1$ and satisfies

$$
\dim_F\operatorname{span}_F\{x^{q^i}:0\le i<n\}=\deg m_x.
$$

In particular $m_0=1$. For $n\ge 2$ the span has codimension one exactly when
$m_x=(X^n-1)/(X-a)$ for some $a\in F^\times$ with $a^n=1$. The quotient removes just one copy of $X-a$, even for a repeated root.

## Depends on

- [Finite fields](../../../finite-field-existence.md)
- [The relative Frobenius automorphism](../../../structure-of-finite-fields/frobenius-is-an-automorphism.md)
- [Polynomials in one variable](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Span of a set of vectors](../../../../../LinearAlgebra/bases-and-dimension/span.md)
- [Finite-dimensional vector spaces](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)

## Proof depends on

- [The field equation in a finite field](../../../structure-of-finite-fields/every-element-is-a-root-of-x-pow-q-sub-x.md)
- [Euclidean division over a field](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/euclidean-division-over-a-field.md)
- [The factor theorem](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/factor-theorem.md)

## Expansion

Separate the least monic relation from the basis of the conjugate span, including the empty basis for zero.

## Sources

Derived here, with the polynomial and span conventions of the ATLAS pages linked above. The annihilator concerns the action of Frobenius on one vector, not the minimal polynomial of $x$ as a field element.
