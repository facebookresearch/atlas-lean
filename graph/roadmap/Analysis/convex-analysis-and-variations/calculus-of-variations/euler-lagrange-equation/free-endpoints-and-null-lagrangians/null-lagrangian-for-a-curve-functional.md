# Null Lagrangian for a curve functional

For a smooth real integrand $N(x,y,v)$ with $x\in[0,1]$ and $y,v\in\mathbb R^m$, form $F(u)=\int_0^1 N(x,u(x),u'(x))\,dx$. Its Euler operator on smooth curves is

$$
 E_N(u)(x)=N_y(x,u(x),u'(x))-\frac d{dx}N_v(x,u(x),u'(x)).
$$

The integrand is a null Lagrangian if $E_N(u)$ vanishes identically for every smooth curve $u$. Here $N_y$ and $N_v$ are the position and velocity gradients, and $d/dx$ differentiates the latter along the curve.

## Depends on

- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative of the Lagrangian in position](../lagrangian-partial-x.md)
- [Partial derivative of the Lagrangian in velocity](../lagrangian-partial-v.md)
- [Gradient of a function on Euclidean coordinate space](../../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md): for vector-valued curves take the gradients with respect to position and velocity.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=38), §13.7, Definition 13.39, p. 415, and the definition spanning pp. 416–417 (not read; unverified).
