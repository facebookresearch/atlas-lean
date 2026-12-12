# Fourier transforms of three radial exponential profiles in three dimensions

For $a>0$ and $j=0,1,2$, let $u_j(x)=|x|^j e^{-a|x|}$ on $\mathbb R^3$ (with $u_0(0)=1$). Write $k=|\xi|$ and $D=a^2+k^2$. With the angular-frequency convention $\widehat u(\xi)=(2\pi)^{-3}\int_{\mathbb R^3}e^{-ix\cdot\xi}u(x)\,dx$, the transforms are

$$\widehat u_0(\xi)=\frac{a}{\pi^2D^2},\qquad \widehat u_1(\xi)=\frac{3a^2-k^2}{\pi^2D^3},\qquad \widehat u_2(\xi)=\frac{12a(a^2-k^2)}{\pi^2D^4}.$$

These are ordinary absolutely convergent integrals at every frequency, including $k=0$.

## Depends on

- [Fourier integral at an inverse continuous character](fourier-integral.md): the Fourier character uses negative phase. The forward factor here is $(2\pi)^{-3}$ rather than a unitary normalization.
- [Euclidean three-space](../../potential-theory/harmonic-extension-to-a-half-space/r3.md): the norm, dot product and volume are Euclidean in dimension three.

## Proof depends on

- [Change of variables to spherical coordinates](../../real-functions/multivariable-calculus/integral-comp-spherical-symm.md): rotate the polar axis to align with $\xi$ when $k>0$. At radius $r$ the angular integral is $2\pi\int_{-1}^1e^{-ikr v}\,dv=4\pi\sin(kr)/(kr)$. The radial volume factor is $r^2$. Thus $\widehat u_0=(2\pi^2 k)^{-1}\int_0^\infty r e^{-ar}\sin(kr)\,dr$. Integrating the exponential with complex rate $a-ik$ by parts gives $\int_0^\infty r e^{-(a-ik)r}\,dr=(a-ik)^{-2}$, whose imaginary part is $2ak/D^2$. At $k=0$ the angular integral is $4\pi$, and $\int_0^\infty r^2e^{-ar}\,dr=2/a^3$ by two integrations by parts; this yields the same first formula.
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): for a fixed $a>0$ and rates in $[a/2,3a/2]$, the first two rate derivatives of the kernel are bounded by $(1+r^2)e^{-ar/2}$. This is integrable in three dimensions, using the radial volume element. Therefore $-\partial_a\widehat u_0=\widehat u_1$ and $\partial_a^2\widehat u_0=\widehat u_2$, including at zero frequency. Differentiating $aD^{-2}$ gives $(k^2-3a^2)D^{-3}$ and then $12a(a^2-k^2)D^{-4}$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=207), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). These three transforms are posed as an exercise in the Problems to §§5.1–5.2, Problem 8(e–g), printed p. 197, which explicitly permits the three-dimensional case. The radial sine formula and its normalization are in Example 5.2.A.4, (5.2.A.8), p. 190.
