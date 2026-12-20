# Exact iterates of the double-layer boundary operator on an ellipse

**Sign and boundary convention.** On the ellipse $\Gamma$ parametrized counterclockwise by $z(\theta)=(a\cos\theta,b\sin\theta)$ with $a>b>0$, take the **outward source normal**, the kernel $+(2\pi)^{-1}\log|x-y|$, and **no leading minus sign**. The operator below is the integral *on* the boundary, not an interior or exterior trace with a jump term:

$$
 (Kf)(x)=\frac1{2\pi}\int_\Gamma \frac{(y-x)\cdot\nu_y}{|y-x|^2}f(y)\,ds_y,\qquad x\in\Gamma.
$$

Its diagonal singularity is removable. Identify $f$ with $f(z(\theta))$, let $d\mu=d\theta/(2\pi)$, $\Pi f=\int f\,d\mu$, $Rf(\theta)=f(-\theta)$, and put $q=(a-b)/(a+b)$. With $P_r(u)=(1-r^2)/(1-2r\cos u+r^2)$ and $C_rf(\theta)=\int P_r(\theta-\phi)f(\phi)\,d\mu(\phi)$, for every integer $k\ge1$,

$$
 2K=C_qR,\qquad (2K)^k=C_{q^k}R^k.
$$

Thus even iterates use ordinary Poisson convolution and odd iterates also reflect the argument. On complex $L^2(d\mu)$ the spectrum of $K$ consists of $1/2$ on the constants, $q^n/2$ on $\cos(n\theta)$ and $-q^n/2$ on $\sin(n\theta)$ for $n\ge1$, together with the limit point $0$, which is not an eigenvalue.

On the full space $L^\infty(\Gamma)$ the sharp error after subtracting the **angular** mean is

$$
 \big\|(2K)^k-\Pi\big\|_{\infty\to\infty}=\frac{4}{\pi}\arcsin(q^k).
$$

This is not an estimate with the normalized perimeter average in place of $\Pi$. Bounded measurable inputs attain this norm. On $C(\Gamma)$ the operator norm is the same, but no unit continuous input attains it.

## Depends on

- [Free-space fundamental solution of the negative Laplacian](free-space-fundamental-solution.md)
- [Green's function and Poisson kernel of a ball](green-and-poisson-kernels-of-a-ball.md)

## Proof depends on

- [Gradient of the free-space fundamental solution](gradient-of-the-free-space-kernel.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Fourier series of a square-integrable function converge in L²](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)
- [The Poisson kernel has average one](../poisson-integral-formula-on-a-disc/circle-average-poisson-kernel.md)
- [Integral operator with a continuous kernel](../../operator-theory/integral-and-multiplication/integral-operators-with-continuous-kernels/kernel-operator.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

A good expansion links:

- the double-layer kernel on the ellipse in the angle $\theta$: for $x=z(\theta)$ and $y=z(\phi)$ with $\phi\ne\theta$, the integrand of $2K$ is $P_q(\theta+\phi)\,d\mu(\phi)$ (no page yet);
- the Fourier expansion $P_r(u)=\sum_{n\in\mathbb Z}r^{|n|}e^{inu}$ for $0\le r<1$ and the resulting semigroup identity $C_rC_s=C_{rs}$ (no page yet);
- the $L^1(d\mu)$ norm of $P_r-1$, equal to $\frac4\pi\arcsin r$ for $0<r<1$ (no page yet);
- the norm of an integral operator with a continuous kernel on $L^\infty$, and on continuous functions, as the supremum of the $L^1$ norms of its rows (no page yet);
- [The Poisson kernel has average one](../poisson-integral-formula-on-a-disc/circle-average-poisson-kernel.md);
- [Spectrum of a diagonal operator](../../operator-theory/integral-and-multiplication/diagonal-operators/spectrum-diagonal-clm.md);
- [Fourier series of a square-integrable function converge in L²](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=234), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.3.4, (6.3.10), printed p. 224, for the elliptic coordinate parametrization; §6.4.2, (6.4.13)–(6.4.14), printed pp. 228–229, for the disk Poisson kernel and Fourier series; and §7.2, (7.2.8), printed p. 253, for the planar logarithmic normalization. The main result is derived here.
