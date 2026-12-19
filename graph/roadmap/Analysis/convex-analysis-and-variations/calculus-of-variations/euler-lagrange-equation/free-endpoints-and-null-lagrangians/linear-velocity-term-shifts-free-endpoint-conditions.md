# A linear velocity term shifts the free endpoint conditions

For a scalar curve on $[0,1]$, let $\alpha\in\mathbb R$ be constant and let $f$ be a smooth real function on $[0,1]$. For the action

$$
 I_\alpha(u)=\int_0^1\left(\tfrac12(u')^2+\alpha u'-fu\right)\,dx,
$$

if $u\in C^2([0,1])$ and $\left.\frac{d}{d\varepsilon}I_\alpha(u+\varepsilon h)\right|_{0}=0$ for every $h\in C^1([0,1])$, then $-u''-f=0$ on $(0,1)$ and $u'(0)+\alpha=u'(1)+\alpha=0$. The two endpoint derivatives are taken from inside $[0,1]$. The integrand $N(x,y,v)=v$ is null: its velocity derivative is one and its position derivative is zero.

## Depends on

- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative of the Lagrangian in position](../lagrangian-partial-x.md)
- [Partial derivative of the Lagrangian in velocity](../lagrangian-partial-v.md)
- [Null Lagrangian for a curve functional](null-lagrangian-for-a-curve-functional.md)

## Proof depends on

- [Natural boundary conditions at two free endpoints](natural-boundary-conditions-at-two-free-endpoints.md): the position derivative is $-f$ and the velocity derivative is $u'+\alpha$.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, §13.7, Example 13.40, p. 417](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=40), for the interior equation and the shifted conditions at both ends, in the smooth-Lagrangian setting of (13.66), p. 410 (not read; unverified).
