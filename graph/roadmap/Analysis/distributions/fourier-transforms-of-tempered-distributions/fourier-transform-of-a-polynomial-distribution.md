# Fourier transform of a polynomial as derivatives of the point mass

Let $p(x)=\sum_\alpha c_\alpha x^\alpha$ be a complex polynomial in $n$ real variables (a finite sum). Regard $p$ as the tempered distribution $\langle T_p,\varphi\rangle=\int p(x)\varphi(x)\,d\lambda(x)$ for $d\lambda=(2\pi)^{-n/2}\,dm$ and ordinary Lebesgue measure $m$. For the angular Fourier transform,

$$
 \mathcal F T_p=p(i\partial)\delta_0.
$$

Here $\delta_0$ is evaluation at the origin, and $p(i\partial)=\sum_\alpha c_\alpha i^{|\alpha|}\partial^\alpha$, where $|\alpha|$ is the sum of the entries of $\alpha$. In terms of a Schwartz test $\varphi$, the equality says precisely

$$
 \langle\mathcal F T_p,\varphi\rangle=\bigl(p(-i\partial)\varphi\bigr)(0).
$$

## Depends on

- [Angular Fourier transforms on tempered distributions](angular-fourier-transforms-on-tempered-distributions.md)
- [Multi-index monomial](../../harmonic-analysis/integral-transforms/hausdorff-moment-problem/monomial-2.md)
- [Mixed Partial](../spaces-of-test-functions/mixed-partial.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md): differentiating the exponential kernel gives a frequency coordinate.
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md): after integration by parts, invert the Schwartz transform at the origin.

## Expansion

Attach repeated coordinate integration by parts for a Schwartz test against the angular Fourier kernel in Driver’s Example 34.52, p. 747, using (32.5), p. 685.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part I](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=757), UC San Diego lecture notes, June 9, 2003, §34.5, Example 34.52, p. 747; §32.1, Theorem 32.3(7), (32.5), p. 685 (integration by parts); Notation 32.1, p. 683.
