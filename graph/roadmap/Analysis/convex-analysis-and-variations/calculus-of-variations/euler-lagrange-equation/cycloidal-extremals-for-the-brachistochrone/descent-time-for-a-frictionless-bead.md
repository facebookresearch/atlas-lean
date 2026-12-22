# Descent time for a frictionless bead

Take the downward vertical coordinate to be positive and let $g>0$ be constant gravitational acceleration. A bead starts from rest at $(0,0)$ and moves without friction along a graph $y=u(x)$ to $(a,b)$ with $a,b>0$. For $u$ continuous on $[0,a]$, continuously differentiable and strictly positive on $(0,a]$, the travel-time functional is

$$
\mathcal T[u]=\int_0^a\sqrt{\frac{1+u'(x)^2}{2g\,u(x)}}\,dx,\qquad u(0)=0,\quad u(a)=b.
$$

The integral is the limit from $[\varepsilon,a]$ as $\varepsilon\downarrow0$; its value may be $+\infty$. The problem is to minimize the travel time between the prescribed endpoints.

## Depends on

- [Real square root](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Lower Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=37), World Scientific, §13.7, Example 13.36, pp. 413–414, conservation of energy for release from rest and the travel-time functional before (13.70).
