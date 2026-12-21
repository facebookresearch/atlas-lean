# Term count of a chosen rational presentation

Let $k$ be an algebraically closed field of characteristic zero. For $P,Q\in k[x]$ with $Q\ne0$, the **term count of the presentation** $P/Q$ of a rational function is

$$
\bigl|\{i\ge0:[x^i]P\ne0\}\bigr|+\bigl|\{i\ge0:[x^i]Q\ne0\}\bigr|,
$$

where $[x^i]$ extracts the coefficient of the nonnegative integer power $x^i$. Count a nonzero constant coefficient in each polynomial where it occurs. An exponent occurring in both polynomials contributes twice. The zero polynomial contributes no terms. The count uses the displayed pair, without cancelling common factors.

## Depends on

- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Cardinality of a finite set](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)
- [Every element of the fraction field is a quotient of embedded elements](../../../rings-and-fields/integral-domains-and-fields-of-fractions/quotients-of-embedded-domain-elements.md), with $k[x]$ as the domain.

## Proof depends on

None; this is a definition.

## Sources

- Clemens Fuchs and Umberto Zannier, [*Composite rational functions expressible with few terms*](https://ems.press/journals/jems/articles/4246), *Journal of the European Mathematical Society* **14** (2012), no. 1, 175–208, [DOI 10.4171/JEMS/299](https://doi.org/10.4171/JEMS/299), [published text](https://ems.press/content/serial-article-files/31810), §1, opening paragraph, p. 175; notation, p. 176; Main Theorem and the comment on common factors, p. 177; the count in §3, pp. 184–185.
