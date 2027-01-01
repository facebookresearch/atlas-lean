# Square-root bounds for the inverse hyperbolic cosine at one

For real $x>0$ put $u=\operatorname{arcosh}(1+x)$, where $\operatorname{arcosh} y=\log(y+\sqrt{y^2-1})$ for $y\ge1$. Then

$$
\frac{\sqrt{2+x}}{1+x}\le \frac{u}{\sqrt{x}}\le\sqrt{2+x}.
$$

In particular,

$$
\lim_{x\downarrow0}\frac{\operatorname{arcosh}(1+x)}{\sqrt{x}}=\sqrt{2}.
$$

## Depends on

- [The preimage criterion for filter limits](../../../../Order/filters/filter-bases/the-preimage-criterion-for-filter-limits/the-preimage-criterion-for-filter-limits.md)
- [Real logarithm](../exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Hyperbolic sine of the inverse hyperbolic cosine](hyperbolic-sine-of-the-inverse-hyperbolic-cosine.md)
- [Complex hyperbolic sine](../exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-sine.md)
- [The complex exponential is holomorphic and equal to its own derivative](../exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md).
- For real $s$ the functions $\sinh s=(e^s-e^{-s})/2$ and $\cosh s=(e^s+e^{-s})/2$ are each the derivative of the other. The logarithm is increasing on positive arguments and inverts the exponential there.
- The nonnegative square root is continuous and multiplicative on nonnegative reals. A function trapped between two functions with the same right limit has that limit.

## Expansion

Check the nonnegative branch in the logarithmic formula. Apply the mean value theorem to $\sinh$ between zero and $u$, then bound the intermediate hyperbolic cosine by its endpoint values. Take the limit only after dividing the bounds by $\sqrt{x}$.

## Sources

- Mathlib, `Real.arcosh` and `Real.sinh_arcosh`, for the convention and the hyperbolic sine identity. The inequalities follow by the mean value theorem.
