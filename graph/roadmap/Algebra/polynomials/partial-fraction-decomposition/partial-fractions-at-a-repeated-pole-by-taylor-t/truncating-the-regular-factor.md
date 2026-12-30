# The numerator at zero from a truncated power series

Let $K$ be an algebraically closed field and $N,E\in K[t]$ with $E(0)\ne0$. For an integer $m\ge1$, put $D=t^mE$. Write $U/t^m$ for the proper partial fraction belonging to the factor $t^m$ in $N/D$. Here $U=0$ or $\deg U<m$. For $F(t)=\sum_{j\ge0}c_jt^j$ let $[F]_{<m}=\sum_{j=0}^{m-1}c_jt^j$. Then

$$U=t^m\operatorname{Frac}(N/D,t^m)=\left[\frac{N(t)}{E(t)}\right]_{<m}.$$

The quotient being expanded at zero is $N/E$, which is regular there. Dividing $U$ by $t^m$ gives the negative-power part of the Laurent expansion of $N/D$.

## Depends on

- [Units of the power series ring](../../../../RingTheory/formal-power-series/units-order-and-completion/unit-criterion.md), since the nonzero constant coefficient of $E$ makes division by $E$ possible in $K[[t]]$.
- [Field](../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md), for the algebraically closed field setting.

## Proof depends on

- [Partial fractions for two coprime factors](../partial-fractions-for-two-coprime-factors.md), for the factors $t^m$ and $E$
- If $f$ and $g$ are coprime in the sense of a Bézout identity, then so are $f^m$ and $g$ (`IsCoprime.pow_left` in Mathlib), for the coprimality of $t^m$ and $E$
- [Formal geometric series with zero constant coefficient](../../../../RingTheory/formal-power-series/majorants-convergence-and-coefficient-bounds/formal-geometric-series.md), for expanding the inverse of a series with nonzero constant after normalization.

## Related results

- [Translation of the partial fraction belonging to a chosen factor](translation-of-a-chosen-fraction.md)

## Sources

- Guoce Xin, [*The Ring of Malcev-Neumann Series and the Residue Theorem*](https://arxiv.org/pdf/math/0405133v1), Ph.D. dissertation, Brandeis University, May 2004, §2-4, algebraically closed field setting and truncation on p. 79; Theorem 2-4.11 and its proof, pp. 80–81.
