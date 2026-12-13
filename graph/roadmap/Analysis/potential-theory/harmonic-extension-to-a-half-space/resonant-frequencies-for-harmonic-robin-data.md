# Resonant frequencies for Robin data on the upper half-plane

Let $f$ be a complex Schwartz function on the line, $F(k)=(2\pi)^{-1}\int f(x)e^{-ikx}\,dx$, and $\alpha\in\mathbb C$. Seek harmonic functions with inward boundary condition $(u_y+\alpha u)(x,0)=f(x)$ in the class

$$
u(x,y)=\int_{\mathbb R}e^{ikx-|k|y}\,d\mu(k),\qquad y\ge0,\qquad \int_{\mathbb R}(1+|k|)\,d|\mu|(k)<\infty,
$$

where $\mu$ is a complex Borel measure. Write $Z_\alpha=\{k\in\mathbb R:|k|=\alpha\}$. A solution exists **if and only if** $F$ vanishes at every point of $Z_\alpha$. All solutions in this class have the amplitude

$$
d\mu(k)=\frac{F(k)}{\alpha-|k|}\,dk+\sum_{q\in Z_\alpha}c_q\,\delta_q,
$$

with arbitrary complex $c_q$; the density needs no value assigned at the exceptional frequencies. For $\alpha\notin[0,\infty)$ there is no restriction and the solution is unique. For $\alpha=0$ the condition is zero mean and the ambiguity is a constant. For real $\alpha>0$ there are two independent conditions $F(\pm\alpha)=0$ and the homogeneous waves are $e^{-\alpha y}e^{\pm i\alpha x}$. The criterion is for finite measure amplitudes with finite first moment, not for principal-value distribution amplitudes.

## Depends on

- [Is Harmonic On](../../not-yet-classified/amr22-problem3027/is-harmonic-on.md): the real and imaginary parts satisfy the planar Laplace equation in the open half-plane.
- [Complex measure with regular total variation](../../../MeasureTheory/integration/compact-riesz-representations/regular-complex-measure.md): the complex frequency measure has finite total variation, and its absolute first moment ensures the inward derivative exists at the boundary.
- [Fourier transform in angular frequency](../../harmonic-analysis/wavelets/wavelet-scattering-transform/angular-fourier.md): the frequencies are angular; the extra factor $1/(2\pi)$ in $F$ puts all normalization in the forward transform.

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): each mode is harmonic for $y>0$: two horizontal derivatives give $-k^2$ and two vertical derivatives give $|k|^2$. At positive heights any polynomial in $k$ times the exponential damping stays bounded locally in height. At $y=0$ the one-sided first derivative has the integrable majorant $|k|$ against total variation. The inward Robin trace is thus the inverse Fourier integral of $(\alpha-|k|)\mu$.
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md): inversion of the Schwartz datum gives $f$ from $F(k)\,dk$. The inverse integrals of two finite measures agree only if the measures agree: write a smooth compactly supported frequency test by Fourier inversion, integrate it against their difference and interchange integrals (the transformed test decays rapidly). A zero inverse transform thus annihilates every test, hence the measure is zero by smooth approximation of continuous compactly supported tests and regularity. Consequently $(\alpha-|k|)\mu=F(k)\,dk$. Off its zero set this determines the density by division; a remaining measure supported on the finite zero set is precisely a sum of atoms.
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): at a zero $q$ the modulus of the denominator equals $|k-q|$ near $q$, including the two sides of $q=0$ when $\alpha=0$. A nonzero $F(q)$ therefore makes the absolute integral diverge logarithmically. If $F(q)=0$, integrating its bounded derivative gives $F(k)=O(|k-q|)$, so the quotient is locally bounded. Rapid decay at infinity supplies the required absolute first moment. Each permitted atom is killed by the boundary multiplier, completing both directions.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=216), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Solvability for this sign of the inward Robin law is posed as an exercise in the Problems to §5.3, Problem 3, printed p. 206, with the explicit split between parameters on and off the nonnegative real axis. The bounded-height modes are in (5.3.15)–(5.3.17), p. 200; see (5.1.8)–(5.1.9), p. 177 for normalization. The finite-measure class and atomic classification specify the solution given here.
