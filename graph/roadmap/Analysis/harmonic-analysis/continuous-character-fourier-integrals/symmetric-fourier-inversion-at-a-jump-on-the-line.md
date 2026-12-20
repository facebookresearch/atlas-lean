# Symmetric Fourier inversion at a jump on the line

Let $f:\mathbb R\to\mathbb C$ be integrable and piecewise $C^1$ with finitely many pieces and finite one-sided values of $f$ and $f'$ at their finite ends. Use the angular-frequency convention

$$C(k)=\frac1{2\pi}\int_{\mathbb R} f(y)e^{-iky}\,dy.$$

At an interior jump $x$ of $f$, inversion with one **common** frequency cutoff gives

$$\lim_{R\to\infty}\int_{-R}^R C(k)e^{ikx}\,dk=\tfrac12\big(f(x-)+f(x+)\big).$$

The value assigned to $f(x)$ does not affect this limit. This principal value is not a claim of convergence as the lower and upper cutoffs tend independently to infinity.

## Depends on

- [Conjugate-character scalar formula of the Fourier integral](fourier-integral-apply.md): take the character with angular frequency $k$ and include the forward factor $1/(2\pi)$.
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): one-sided traces come from the smooth pieces on either side of the chosen jump.

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): interchange the spatial integral and the integral over the finite frequency interval; the absolute double integral is bounded by $2R\|f\|_1$ before normalization. The resulting kernel is $\sin(Rh)/(\pi h)$.
- [The Dirichlet integral](../../special-functions/elementary-transcendental-functions/sine-integral/tendsto-sine-integral-at-top.md): on a fixed short interval on either side of zero, the constant one-sided trace contributes half its value in the limit.
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): away from zero on a compact interval, integration by parts on each smooth piece makes its oscillatory integral tend to zero. Far tails are small by integrability, while near zero the bounded one-sided derivatives control the error from replacing $f$ by its traces.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=193), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 5.1.B, (5.1.B.2), (5.1.B.4), (5.1.B.6) and (5.1.B.8), pp. 183–184; Definition 5.1.1, (5.1.8)–(5.1.9), pp. 177–178, for the transform convention. The discussion transfers the midpoint value to the Fourier integral and distinguishes symmetric from independent cutoffs. Integrability on the line and one-sided regularity specify a sufficient classical setting.
