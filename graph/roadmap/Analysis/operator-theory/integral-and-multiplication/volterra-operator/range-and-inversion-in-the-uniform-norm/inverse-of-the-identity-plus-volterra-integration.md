# Inverse of the identity plus Volterra integration

On $X=C([0,1],\mathbb R)$ with the supremum norm, let $I$ denote the identity and $V$ the operator of integration from zero. For each $g\in X$ there is exactly one $f\in X$ with $(I+V)f=g$, and the inverse is given at every $x\in[0,1]$ by

$$
((I+V)^{-1}g)(x)=g(x)-\int_0^x e^{-(x-t)}g(t)\,dt.
$$

## Depends on

- [The Volterra operator](../volterra-operator.md)
- [The domain of the Volterra operator](../volterra-space.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [A first-order equation for the primitive](a-first-order-equation-for-the-primitive.md)
- [Variation of constants on a compact interval](../../../../ordinary-differential-equations/variation-of-constants-on-a-compact-interval.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 5](https://www.math.ucdavis.edu/~hunter/book/ch5.pdf#page=15), World Scientific, §5.3, Example 5.29, p. 104, solution of the primitive equation and formula for the inverse.

## Related topics

- [Nonzero reals lie in the resolvent set of the Volterra operator](../volterra-operator-mem-resolvent-set-of-n.md)
- [Singular system of Volterra integration on an interval](../on-l2/singular-system-on-an-interval.md)
