# Testing integral values on algebraic integers of exact degree

Fix an algebraic closure $\overline{\mathbb Q}$ of $\mathbb Q$. An algebraic integer is an element of this closure that satisfies a monic polynomial in $\mathbb Z[X]$. For an integer $n\ge 1$, let $A_{=n}$ consist of the algebraic integers $\alpha$ with $[\mathbb Q(\alpha):\mathbb Q]=n$, and let $A_{\le n}$ consist of those with $[\mathbb Q(\alpha):\mathbb Q]\le n$.

For every $f\in\mathbb Q[X]$,

$$
f(A_{=n})\subseteq A_{\le n}
\quad\Longleftrightarrow\quad
f(A_{\le n})\subseteq A_{\le n}.
$$

Thus the test uses every algebraic integer of degree exactly $n$ in the chosen closure. Its value need not have degree $n$: since $f(\alpha)\in\mathbb Q(\alpha)$, the degree of the value cannot exceed the degree of the input. In either inclusion the condition on the value is integrality over $\mathbb Z$, not membership in $\mathbb Z$.

## Depends on

- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closure-existence.md) supplies the common ambient field; [Integral closure of ℤ in a field and the ring of integers of a number field](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers.md) describes its elements integral over $\mathbb Z$.
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md) gives the polynomial ring with coefficient field $\mathbb Q$, and the [Tower law for degrees of field extensions](../../../../LinearAlgebra/bases-and-dimension/tower-law.md) applies to $\mathbb Q\subseteq\mathbb Q(f(\alpha))\subseteq\mathbb Q(\alpha)$.

## Proof depends on

- Frisch's density result, as recalled by Peruginelli (v3, p. 4 and Remark 3.5, p. 12), says that integer matrices with irreducible characteristic polynomial suffice to test whether a rational polynomial takes integer-matrix values on all $n\times n$ integer matrices.
- Peruginelli's Theorem 3.1 (v3, p. 10), applied in §3.2 to the common ring in (12), identifies its integral closure both with the ring tested on $A_{=n}$ and with the ring tested on $A_{\le n}$.

## Expansion

Formalize Theorem 1.2 with both input sets in the same algebraic closure and the degree-at-most-$n$ set as the target of both inclusions.

## Sources

- Giulio Peruginelli, [*Integral-valued polynomials over sets of algebraic integers of bounded degree*](https://doi.org/10.1016/j.jnt.2013.11.007), *Journal of Number Theory* **137** (2014), 241–255. Locators for [arXiv:1301.2045v3](https://arxiv.org/pdf/1301.2045v3): the sets and rings on pp. 2–3, Theorem 1.2 on p. 3, and the proof in §3.2 on pp. 13–14. Peruginelli credits Loper and Werner with introducing the ring tested on all inputs of bounded degree.
