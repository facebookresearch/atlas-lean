# The error of the nonuniform periodic trapezoid rule is $\int v'f'$ for the piecewise quadratic kernel $v(x_j+z)=z(h_j-z)/2$

Let $L>0$ and let $f:\mathbb R\to\mathbb R$ be $L$-periodic and absolutely continuous on every compact interval; write $f'$ for its derivative where it exists and $0$ elsewhere. Let $m\ge1$, $x_1<x_2<\cdots<x_m<x_{m+1}=x_1+L$, $h_j=x_{j+1}-x_j$, and

$$Q(f)=\sum_{j=1}^m h_j\,\frac{f(x_j)+f(x_{j+1})}2 .$$

Define $v:[x_1,x_1+L]\to\mathbb R$ by $v(x_j+z)=z(h_j-z)/2$ for $0\le z\le h_j$, $j=1,\dots,m$, and extend it $L$-periodically. Then $v$ is continuous, nonnegative, Lipschitz, vanishes at every $x_j$, has derivative $v'(x_j+z)=h_j/2-z$ for $0<z<h_j$, and

$$\int_0^Lf(x)\,dx-Q(f)=\int_{x_1}^{x_1+L}v'(x)f'(x)\,dx,\qquad \int_{x_1}^{x_1+L}v'(x)^2\,dx=\int_{x_1}^{x_1+L}v(x)\,dx=\frac1{12}\sum_{j=1}^mh_j^3 .$$

For equal gaps $h_j=L/m$, $Q$ is the composite trapezoidal rule on one period.

## Depends on

- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Quadrature rule](quadrature-rule.md)

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): applied on each $[x_j,x_{j+1}]$ to $p_jf$, where $p_j$ is the slope polynomial of $v$ on that gap.
- [Derivative of a product of functions with values in a normed algebra](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): the product rule for $p_jf$ where $f$ is differentiable.
- [From one period of Lebesgue measure to circle measure](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/regularity-and-divergence-of-fourier-sums/circle-measure-from-one-period.md): integrals of an $L$-periodic function over any two periods agree.
- The product of a polynomial and an absolutely continuous function on a compact interval is absolutely continuous (plain text).

## Related topics

- [Composite trapezoidal rule](trapezoidal-integral.md)

## Expansion

- Formalize the error identity of the nonuniform periodic trapezoid rule.

## Sources

- The result is derived here.
