# Inward Robin data and tangential frequency

For the upper half-plane $H=\{(x,y)\in\mathbb R^2:y>0\}$ the boundary quantity for a harmonic function $u$ considered here is

$$h(x)=(u_y-\alpha u)(x,0),\qquad \alpha\ge0.$$

Boundary values are limits from $y>0$. The derivative $u_y$ points into $H$, not along its outward normal. Positive $\alpha$ gives the Robin condition, while $\alpha=0$ prescribes the inward Neumann derivative. For the tangential coordinate $x$ we use angular frequency $\xi$, with the Fourier pair

$$\widehat h(\xi)=\frac{1}{2\pi}\int_{\mathbb R} h(x)e^{-ix\xi}\,dx,\qquad h(x)=\int_{\mathbb R}\widehat h(\xi)e^{ix\xi}\,d\xi$$

when inversion applies. A transform in $x$ leaves the height $y$ as a parameter.

## Depends on

- [The Euclidean plane](../r2.md)
- [Is Harmonic On](../../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Fourier transform in angular frequency](../../../harmonic-analysis/wavelets/wavelet-scattering-transform/angular-fourier.md): the angular-frequency convention here includes the additional factor $1/(2\pi)$ on the forward transform.
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=211), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.1.2, Definition 5.1.1, (FT) and (IFT), pp. 177–178; §§5.3.3–5.3.4, (5.3.13)–(5.3.21), pp. 199–201.
