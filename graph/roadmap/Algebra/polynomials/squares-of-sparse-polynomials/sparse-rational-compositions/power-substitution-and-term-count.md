# Descent of a presentation through a power substitution

Let $k$ be algebraically closed of characteristic zero, $m>1$ an integer and $F\in k(t)$ nonconstant. Suppose $P,Q\in k[x]$ satisfy $Q\ne0$ and $P(x)/Q(x)=F(x^m)$. Write

$$
P(x)=\sum_{i=0}^{m-1} x^i P_i(x^m),\qquad
Q(x)=\sum_{i=0}^{m-1} x^i Q_i(x^m)
$$

with $P_i,Q_i\in k[t]$. For every $0\le i<m$ one has $P_i(t)=F(t)Q_i(t)$. At least one $Q_i$ is nonzero. For each such index the presentation $P_i/Q_i$ of $F$ has at most as many terms as $P/Q$, counting numerator and denominator separately, constants included, before cancellation.

## Depends on

- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Polynomials in one variable](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Fractions of elements of a domain](../../../rings-and-fields/integral-domains-and-fields-of-fractions/quotients-of-embedded-domain-elements.md)
- [Term count of a chosen rational presentation](terms-in-a-rational-presentation.md)

## Proof depends on

- [Transcendence of nonconstant rational functions](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/nonconstant-transcendental.md)
- [Degree of a reduced rational function](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/extension-degree.md), for the extension defined by $x^m$.

## Sources

- Clemens Fuchs and Umberto Zannier, [*Composite rational functions expressible with few terms*](https://ems.press/content/serial-article-files/31810), *J. Eur. Math. Soc.* **14** (2012), no. 1, 175–208, §3, pp. 185–186 (grouping exponents modulo the power).
