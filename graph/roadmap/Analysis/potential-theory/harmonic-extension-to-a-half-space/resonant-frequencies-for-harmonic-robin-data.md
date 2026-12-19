# Resonant frequencies for Robin data on the upper half-plane

Let $f$ be a complex Schwartz function on the line, $F(k)=(2\pi)^{-1}\int f(x)e^{-ikx}\,dx$, and $\alpha\in\mathbb C$. Seek functions $u$, harmonic in the open half-plane $y>0$, with inward boundary condition $(u_y+\alpha u)(x,0)=f(x)$ for every real $x$, where $u_y(x,0)$ is the one-sided derivative in $y$ from $y>0$, in the class

$$
u(x,y)=\int_{\mathbb R}e^{ikx-|k|y}\,d\mu(k),\qquad y\ge0,\qquad \int_{\mathbb R}(1+|k|)\,d|\mu|(k)<\infty,
$$

where $\mu$ is a complex Borel measure. Write $Z_\alpha=\{k\in\mathbb R:|k|=\alpha\}$. A solution exists **if and only if** $F$ vanishes at every point of $Z_\alpha$. All solutions in this class have the amplitude

$$
d\mu(k)=\frac{F(k)}{\alpha-|k|}\,dk+\sum_{q\in Z_\alpha}c_q\,\delta_q,
$$

with arbitrary complex $c_q$; the density needs no value assigned at the exceptional frequencies. For $\alpha\notin[0,\infty)$ there is no restriction and the solution is unique. For $\alpha=0$ the condition is zero mean and the ambiguity is a constant. For real $\alpha>0$ there are two independent conditions $F(\pm\alpha)=0$ and the homogeneous waves are $e^{-\alpha y}e^{\pm i\alpha x}$. The criterion is for finite measure amplitudes with finite first moment, not for principal-value distribution amplitudes.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Complex measure with regular total variation](../../../MeasureTheory/integration/compact-riesz-representations/regular-complex-measure.md)
- [Fourier transform in angular frequency](../../harmonic-analysis/wavelets/wavelet-scattering-transform/angular-fourier.md)

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

A good expansion links:

- the uniqueness theorem for Fourier–Stieltjes transforms: a complex Borel measure on $\mathbb R$ whose integral of $e^{ikx}$ vanishes for every real $x$ is zero;
- harmonicity in $y>0$ of $\int e^{ikx-|k|y}\,d\mu(k)$ for a finite complex measure $\mu$, with its one-sided $y$-derivative at $y=0$ when $\int|k|\,d|\mu|<\infty$;
- the division step: for a complex measure $\mu$ with $(\alpha-|k|)\,\mu=F(k)\,dk$, the restriction of $\mu$ off $Z_\alpha$ has density $F/(\alpha-|k|)$, which is integrable only if $F$ vanishes on $Z_\alpha$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=216), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Problems to §5.3, Problem 3, printed p. 206, for the boundary-value problem itself: Laplace's equation in the upper half-plane with the inward Robin condition $u_y+\alpha u=f$ on the boundary line. (5.3.15)–(5.3.17), printed p. 200, for the modes $e^{ikx-|k|y}$ from which the solution class is built. (5.1.8)–(5.1.9), printed p. 177, for the Fourier normalization used for $F$. The main result is derived here.
