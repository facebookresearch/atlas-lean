# The numerator at zero from a truncated power series

Let $K$ be an algebraically closed field and $N,E\in K[t]$ with $E(0)\ne0$. For an integer $m\ge1$, put $D=t^mE$. Write $U/t^m$ for the proper partial fraction belonging to the factor $t^m$ in $N/D$. Here $U=0$ or $\deg U<m$. For $F(t)=\sum_{j\ge0}c_jt^j$ let $[F]_{<m}=\sum_{j=0}^{m-1}c_jt^j$. Then

$$U=t^m\operatorname{Frac}(N/D,t^m)=\left[\frac{N(t)}{E(t)}\right]_{<m}.$$

The quotient being expanded at zero is $N/E$, which is regular there. Dividing $U$ by $t^m$ gives the negative-power part of the Laurent expansion of $N/D$.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closure-existence.md), for the algebraically closed field setting.
- [Semirings and formal power series on a free monoid](../../../../TheoryOfComputation/regular-languages/automata-and-expressions/weighted-automata-and-rational-series/semirings-and-formal-power-series.md), for power-series coefficients in one variable.

## Proof depends on

- [Formal geometric series with zero constant coefficient](../../../../RingTheory/formal-power-series/majorants-convergence-and-coefficient-bounds/formal-geometric-series.md), for expanding the inverse of a series with nonzero constant after normalization.
- [Semirings and formal power series on a free monoid](../../../../TheoryOfComputation/regular-languages/automata-and-expressions/weighted-automata-and-rational-series/semirings-and-formal-power-series.md), for the nonnegative powers in the regular terms.

## Expansion

Identify the term with denominator $t^m$ in the two-factor decomposition and compare negative Laurent coefficients with the first $m$ regular coefficients, as in Xin, Theorem 2-4.11 (pp. 80–81).

## Related results

- [Partial fractions for two coprime monic denominators](https://github.com/facebookresearch/atlas-lean/blob/3add838d4497a5f4cf157e4dbb5f1496dfafbe25/graph/roadmap/Algebra/polynomials/partial-fraction-decomposition/two-coprime-denominators.md)
- [Uniqueness of partial fractions with two fixed denominators](https://github.com/facebookresearch/atlas-lean/blob/3add838d4497a5f4cf157e4dbb5f1496dfafbe25/graph/roadmap/Algebra/polynomials/partial-fraction-decomposition/uniqueness-for-two-denominators.md)
- [Translation of the partial fraction belonging to a chosen factor](translation-of-a-chosen-fraction.md)

## Sources

- Guoce Xin, [*The Ring of Malcev-Neumann Series and the Residue Theorem*](https://arxiv.org/pdf/math/0405133v1), Ph.D. dissertation, Brandeis University, May 2004, §2-4, algebraically closed field setting and truncation on p. 79; Theorem 2-4.11 and its proof, pp. 80–81.
