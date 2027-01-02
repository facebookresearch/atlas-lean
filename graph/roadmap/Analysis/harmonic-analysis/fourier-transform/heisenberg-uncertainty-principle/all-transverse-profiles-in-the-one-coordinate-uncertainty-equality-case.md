# All transverse profiles in the one-coordinate uncertainty equality case

Let $f$ be a complex Schwartz function on $\mathbb R^n$, $n\ge1$. Fix $1\le j\le n$ and $a,b\in\mathbb R$. Write $s=x_j$ and $y$ for the other coordinates. Use Lebesgue measure and the unitary angular-frequency transform

$$
\widehat f(p)=(2\pi)^{-n/2}\int_{\mathbb R^n} e^{-ip\cdot x}f(x)\,dx.
$$

Then

$$
\|(s-a)f\|_2\,\|(p_j-b)\widehat f\|_2\ge\tfrac12\|f\|_2^2.
$$

Equality holds exactly when $f=0$ or there are a single real number $c>0$ and a nonzero complex Schwartz function $g$ of the transverse variables such that

$$
f(s,y)=e^{ibs-c(s-a)^2/2}g(y).
$$

For $n=1$, $g$ is a nonzero complex constant. For $n>1$, $g$ need not be Gaussian and may vanish at some points. Every nonzero slice has the same width.

## Depends on

- [Schwartz functions and their seminorm topology](../../../distributions/tempered-distributions/definitions-and-examples/schwartz-space.md)
- [$L^2$ Fourier transforms as limits of integrals over balls](../../time-frequency-representations/l2-fourier-transforms-as-limits-of-integrals-over-balls.md)

## Proof depends on

- [A centered coordinate uncertainty defect for Schwartz functions](a-centered-coordinate-uncertainty-defect-for-schwartz-functions.md): for nonzero $f$, equality requires $\partial_s f=(ib-c(s-a))f$ with one coefficient computed on the full space.
- [Continuous functions equal almost everywhere agree everywhere](../../../../MeasureTheory/measures/regular-measures/supports-and-positivity-of-measures/equality-of-continuous-functions-almost-everywhere.md): the differential equation holds on every slice.
- [Zero derivative on an interval gives a constant](../../../real-functions/differential-calculus/smooth-functions-and-higher-derivatives/functions-with-zero-fourth-derivative-on-an-inte/eq-of-deriv-eq-zero-on-ioo.md): apply this to the real and imaginary parts of $e^{-ibs+c(s-a)^2/2}f(s,y)$ on translated intervals.
- [The Gaussian is a Schwartz function](../../../distributions/schwartz-space/gaussian-mem-schwartz.md): the one-variable Gaussian remains rapidly decreasing with all derivatives after translation, rescaling, and modulation.

## Related topics

- [Heisenberg's uncertainty principle in Fourier form](heisenberg-uncertainty-fourier.md): for $n=1$ and $a=b=0$, changing from $p$ to $\xi=p/(2\pi)$ gives the squared inequality with coefficient $16\pi^2$.
- [Minimum uncertainty and free spreading of a Gaussian packet](../../../../Physics/quantum-theory-and-statistics/uncertainty-and-exchange/minimum-uncertainty-and-free-gaussian-spreading.md): the one-dimensional packet has no transverse variables.

## Sources

The classification in higher dimensions with one common width and an arbitrary nonzero transverse Schwartz profile is derived here.

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=205), AMS Graduate Studies in Mathematics 157 (2014), §7.1: the Fourier conventions (7.3)–(7.4), pp. 187–188, and the inequality, Theorem 7.11, (7.18), printed p. 193 (not read; unverified).
- G. B. Folland and A. Sitaram, *The uncertainty principle: a mathematical survey*, J. Fourier Anal. Appl. 3 (1997), §1, Theorem 1.1 and the equality statement following (1.2), pp. 209–210 (not read; unverified), for translated and modulated Gaussians in one dimension. Corollary 2.6, p. 213 (not read; unverified), concerns the one-coordinate inequality in higher dimensions.
