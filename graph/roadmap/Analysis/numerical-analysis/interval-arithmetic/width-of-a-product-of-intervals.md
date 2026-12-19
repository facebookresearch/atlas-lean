# Width of a product of intervals

For an [interval](interval.md) $X = [a, b]$ write $w(X) = b - a$ for its [width](width.md) and $\lvert X \rvert = \max(\lvert a \rvert, \lvert b \rvert)$ for its magnitude. For intervals $X$ and $Y$, the product $X \cdot Y$ of the [interval arithmetic operations](interval-arithmetic-operations.md) satisfies

$$w(X \cdot Y) \le \lvert X \rvert\, w(Y) + \lvert Y \rvert\, w(X) .$$

## Depends on

- [Interval](interval.md)
- [Width of an interval](width.md)
- [Interval arithmetic operations](interval-arithmetic-operations.md)

## Proof depends on

- The identity $xy - x'y' = x(y - y') + y'(x - x')$ for reals and the triangle inequality for the absolute value.

## Related topics

- [Width mul le](../../not-yet-classified/interval-expressions/width-mul-le.md): the same bound for intervals with rational endpoints.

## Sources

- H. Ratschek and J. Rokne, "Formulas for the width of interval products", *Reliable Computing* 1(1) (1995), 9–14, Section 1, p. 9 (the width $wA = b - a$ and the modulus $\lvert A \rvert = \max\{\lvert a \rvert, \lvert b \rvert\}$ of a real compact interval $A = [a, b]$, and the product $AB = \{ab : a \in A,\ b \in B\}$) and p. 10 (the estimate $w(AB) \le \lvert A \rvert\, wB + \lvert B \rvert\, wA$, which the paper credits to Moore (1965)); Section 2, Corollary 2, p. 12, an exact formula for $w(AB)$ that implies the estimate. <https://www.reliable-computing.org/archive/reliable-computing-journal/1995/reliable-computing-1995-1-pp-9-14.pdf>
