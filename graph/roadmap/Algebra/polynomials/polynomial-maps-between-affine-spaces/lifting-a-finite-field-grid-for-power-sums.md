# Lifting a finite field grid for low-degree power sums

Let $q=p^a$ for a prime $p$ and $a\ge1$, and let $K$ be a finite extension of $\mathbb F_q$. There is a commutative algebra $A$, finite free over $\mathbb Z_{(p)}$, with $A/pA\simeq K$ and a set $S\subset A$ reducing bijectively to $\mathbb F_q\subseteq K$, such that

$$
\sum_{x\in S}x^j\in qA\qquad(0\le j<q-1).
$$

Consequently, for every $n\ge1$ and every polynomial $P\in A[X_1,\ldots,X_n]$ of total degree less than $n(q-1)$,

$$
\sum_{x\in S^n}P(x)\in qA.
$$

Here $qA=p^a A$, not merely $pA$, and the zeroth power is one even at zero.

## Depends on

- The ring $\mathbb Z_{(p)}$ consists of fractions of integers with denominator prime to $p$. In an algebra over this ring, congruence modulo $p^j$ means that the difference belongs to $p^j A$.
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md) for the finite basis over the localized integers.
- A monomial has total degree equal to the sum of its exponents.

## Proof depends on

- [Primitive element theorem](../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/primitive-element-theorem.md) for a finite separable extension; finite fields are perfect.
- Division by a monic polynomial of degree $h$ over a commutative ring gives a unique remainder of degree below $h$, so the quotient has the first $h$ monomials as a module basis.
- Each element of $\mathbb F_q$ satisfies $x^q=x$. A [nonzero polynomial has at most its degree many roots](../../zeros-of-polynomials/card-roots-le-degree.md) over a field.
- The binomial theorem and the finite geometric sum identity.

## Expansion

Check the degree convention in the source. Lift the grid elements as fixed points of the $q$th power modulo $p^a$. For positive exponents below $q-1$, multiply the grid by a lifted nonzero scalar whose corresponding power is not one modulo $p$.

## Sources

- Gary L. Mullen, Daqing Wan and Qiang Wang, *Value sets of polynomial maps over finite fields*, DOI 10.1093/qmath/has026, for the image bound. The comparison here is derived separately.
