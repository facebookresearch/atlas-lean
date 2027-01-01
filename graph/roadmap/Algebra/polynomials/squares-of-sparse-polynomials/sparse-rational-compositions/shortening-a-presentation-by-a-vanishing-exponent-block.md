# Shortening a presentation by a vanishing exponent block

Let $k$ be an algebraically closed field of characteristic zero and $x,y$ elements of an extension field, each transcendental over $k$. Take nonzero $P,Q\in k[t]$ with $P(x)/Q(x)=P(y)/Q(y)$. Partition the union of their supports into nonempty parts $U,W$ with $0\in U$. For $T=P,Q$ let $T_U$ keep precisely the terms of $T$ with exponent in $U$.

Suppose the indexed terms of

$$
P(x)Q(y)-P(y)Q(x)
$$

are partitioned into zero sums, each using only $x$-exponents in $U$ or only $x$-exponents in $W$. Then $Q_U\ne0$ and

$$
\frac{P_U}{Q_U}=\frac{P}{Q}\quad\text{in }k(t).
$$

This new presentation still has at least one nonzero constant coefficient and has strictly smaller term count. No restriction on the $y$-exponents within a part is needed.

## Depends on

- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Term count of a chosen rational presentation](terms-in-a-rational-presentation.md)
- Expand both products separately by distributivity. Each term has a sign, a nonzero scalar coefficient and a pair of exponents for $x,y$ in that order. Keep both occurrences when exponent pairs coincide.

## Proof depends on

- Evaluation at a transcendental element is injective on the polynomial ring and extends to its field of fractions.
- Regrouping a finite sum by a partition preserves its value.

## Expansion

Check the support convention against the source. Sum the parts on the $U$ side and rule out a zero truncated denominator using the constant coefficient before dividing.

## Sources

- Clemens Fuchs and Umberto Zannier, *Composite rational functions expressible with few terms*, J. Eur. Math. Soc. 14 (2012), 175–208, for the Laurent composition bound. The argument here uses the indexed terms of the cross product.
