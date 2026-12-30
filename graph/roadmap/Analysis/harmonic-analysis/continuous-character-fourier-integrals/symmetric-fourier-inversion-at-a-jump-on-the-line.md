# Symmetric Fourier inversion at a jump on the line

Let $f:\mathbb R\to\mathbb C$ be integrable and piecewise $C^1$ with finitely many pieces and finite one-sided values of $f$ and $f'$ at their finite ends. Use the angular-frequency convention

$$C(k)=\frac1{2\pi}\int_{\mathbb R} f(y)e^{-iky}\,dy.$$

At an interior jump $x$ of $f$, inversion with one **common** frequency cutoff gives

$$\lim_{R\to\infty}\int_{-R}^R C(k)e^{ikx}\,dk=\tfrac12\big(f(x-)+f(x+)\big).$$

The value assigned to $f(x)$ does not affect this limit. This principal value is not a claim of convergence as the lower and upper cutoffs tend independently to infinity.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=193), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 5.1.B, (5.1.B.2), (5.1.B.4), (5.1.B.6) and (5.1.B.8), pp. 183–184; Definition 5.1.1, (5.1.8)–(5.1.9), pp. 177–178, for the transform convention. The discussion transfers the midpoint value to the Fourier integral and distinguishes symmetric from independent cutoffs. Integrability on the line and one-sided regularity specify a sufficient classical setting.
