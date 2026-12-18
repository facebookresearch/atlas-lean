# One-sided frequency sums at a jump

Let $f$ be a complex-valued $2\pi$-periodic function, continuously differentiable on each of finitely many open pieces of a period, with finite one-sided limits of $f$ and $f'$ at their ends. Set $c_n=(2\pi)^{-1}\int_0^{2\pi} f(t)e^{-int}\,dt$. Consider separately the positive and negative frequency sums at $x$,

$$\sum_{n=1}^{N} c_n e^{inx},\qquad \sum_{n=1}^{N} c_{-n}e^{-inx}.$$

At a point of continuity both sums have limits, and their sum together with $c_0$ gives $f(x)$. At a genuine jump, where $f(x+)\ne f(x-)$, neither one-sided sum converges. Nevertheless, adding the two sums at the **same** cutoff $N$ and including $c_0$ gives a limit equal to $(f(x+)+f(x-))/2$. The two limits at a period seam are taken using the periodic continuation.

## Depends on

- [Symmetric Fourier partial sums](fourier-partial-sum.md): a symmetric partial sum uses the same cutoff for the positive and negative frequencies. Neither one-sided sum includes the constant coefficient.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): each smooth piece has a derivative with finite limits from inside at both ends; a jump is measured by the traces, independently of the value assigned there.

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrate the derivative of the product of the profile and the exponential on each piece separately, taking the endpoint values from inside that piece.
- [Parseval's identity on the circle](parseval-identity-on-the-circle.md): the piecewise ordinary derivative is square integrable. Its Fourier coefficients divided by the nonzero frequency are absolutely summable by Cauchy–Schwarz.
- [Dirichlet's test for series](../../../sequences-and-series/convergence/numerical-series/exists-tendsto-sum-range-mul-of-bounded.md): away from the jump location the geometric partial sums are bounded, so division by the positive frequency index gives a convergent series for either choice of phase.
- [The alternating harmonic series is not absolutely summable](../../../sequences-and-series/convergence/numerical-series/alternating-harmonic-series/not-summable-abs-alternating-harmonic.md): its absolute-value series is the ordinary harmonic series, whose divergence is the input at the jump itself.
- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](dirichlet-pointwise-convergence.md): piecewise continuous differentiability with finite traces gives bounded variation on a period, so the symmetric sums converge to the average of the traces.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=173), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5.5, Remark 4.5.1(c), p. 163, (4.5.23), with coefficient convention (4.5.19), p. 162, and the piecewise regularity in Definition 4.4.1, p. 152. The remark defines bilateral convergence by convergence of both one-sided sums, says it fails at jumps, and gives the matched-cutoff limit (4.5.23). Together these assertions rule out convergence of either one-sided sum at a genuine jump. The calculation of the individual jump contributions in the description is independent.
