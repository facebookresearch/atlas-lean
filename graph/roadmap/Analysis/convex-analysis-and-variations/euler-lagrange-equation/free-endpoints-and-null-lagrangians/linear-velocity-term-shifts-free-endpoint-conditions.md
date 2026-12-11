# A linear velocity term shifts the free endpoint conditions

For a scalar curve on $[0,1]$, let $\alpha\in\mathbb R$ be constant and $f$ be a given continuous real function. For the action

$$
 I_\alpha(u)=\int_0^1\left(\tfrac12(u')^2+\alpha u'-fu\right)\,dx,
$$

a $C^2$ stationary curve with free endpoints satisfies $-u''-f=0$ on $(0,1)$ and $u'(0)+\alpha=u'(1)+\alpha=0$. The two endpoint derivatives are taken from inside $[0,1]$. The integrand $N(x,y,v)=v$ is null: its velocity derivative is one and its position derivative is zero.

## Depends on

- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative of the Lagrangian in position](../lagrangian-partial-x.md)
- [Partial derivative of the Lagrangian in velocity](../lagrangian-partial-v.md)
- [Null Lagrangian for a curve functional](null-lagrangian-for-a-curve-functional.md)

## Proof depends on

- [Natural boundary conditions at two free endpoints](natural-boundary-conditions-at-two-free-endpoints.md): in this example the first variation is $\int_0^1 ((u'+\alpha)h'-fh)\,dx$, directly by expanding the quadratic in the variation parameter, even for continuous $f$. The interior and endpoint tests give the stated equation and slopes.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=40), §13.7, Example 13.40, printed p. 417.
