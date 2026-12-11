# Cosine series for ramp forcing with zero endpoint slopes

On the unit interval consider

$$
 u''(t)+2u(t)=t\quad(0<t<1),\qquad u'(0)=u'(1)=0.
$$

With the convention that a cosine series starts with half its zeroth coefficient, the solution has the expansion

$$
 u(t)=\frac14+\sum_{\substack{n\ge1\\n\text{ odd}}}
 \frac{-4}{n^2\pi^2(2-n^2\pi^2)}\cos(n\pi t),\qquad 0\le t\le1.
$$

The ramp's mean is $1/2$. The constant mode of the solution is therefore $1/4$, since the second derivative of a constant vanishes. Among the positive modes, only odd indices contribute; their forcing coefficients are $-4/(n^2\pi^2)$.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the slopes are derivatives from inside the interval at the two endpoints.
- [Symmetric Fourier partial sums](../fourier-partial-sum.md): the even extension gives a real cosine sum when frequencies of opposite signs are paired.
- [Convergence of a series in order](../../../../sequences-and-series/convergence/riemann-rearrangement-theorem/ordered-has-sum.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md)

## Proof depends on

- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](../dirichlet-pointwise-convergence.md): the even period-two extension gives the cosine expansion of the forcing after rescaling the angle.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): evaluating $2\int_0^1 t\cos(n\pi t)\,dt$ yields $2((-1)^n-1)/(n^2\pi^2)$ for $n\ge1$.
- [Separated cosine modes for insulated heat flow](../insulated-interval/separated-cosine-modes.md): the spatial factors on a unit interval have zero endpoint slopes. Their second derivatives multiply them by $-n^2\pi^2$, including zero for the constant mode.

## Sources

- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6, version 6.12 (December 11, 2026), [§4.4.3, Example 4.4.4, p. 223](https://www.jirka.org/diffyqs/diffyqs.pdf#page=223) (cosine coefficients and constant-term convention), [p. 224](https://www.jirka.org/diffyqs/diffyqs.pdf#page=224) (solution); [§4.4.2, Theorem 4.4.1, p. 220](https://www.jirka.org/diffyqs/diffyqs.pdf#page=220) (reflection and Fourier series).
