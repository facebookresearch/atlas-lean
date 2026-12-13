# A logarithmic normal slope for the harmonic extension of an exponential cusp

The unique bounded real harmonic function on the right half-plane $x>0$, continuous up to the boundary with $u(0,y)=g(y)=e^{-|y|}$, is

$$
u(x,y)=\frac{2}{\pi}\int_0^\infty\frac{e^{-xk}\cos(ky)}{1+k^2}\,dk.
$$

Although $g$ is Lipschitz, the extension is not Lipschitz in the inward normal direction at the origin. More precisely, as $x\downarrow0$,

$$
\partial_x u(x,0)=-\frac{2}{\pi}\log(1/x)+O(1),\qquad
\sup_{y\in\mathbb R}|u(x,y)-g(y)|=1-u(x,0)=\frac{2}{\pi}x\log(1/x)+O(x).
$$

Thus the cusp itself realizes the uniform error in the boundary trace.

## Depends on

- [Poisson extension of bounded continuous data on a half-space](../green-s-identities-and-green-s-functions/poisson-extension-on-a-half-space.md): rotate the half-space so its inward coordinate is $x$. The Poisson integral is harmonic and takes these bounded continuous data at the boundary.

## Proof depends on

- [Green's function and Poisson kernel of a half-space](../green-s-identities-and-green-s-functions/green-and-poisson-kernels-of-a-half-space.md): in the plane the convolution kernel is $P_x(s)=x/[\pi(x^2+s^2)]$, nonnegative of integral one. It also equals $\pi^{-1}\int_0^\infty e^{-xk}\cos(ks)\,dk$ by integration of an exponential. For $x>0$ Fubini applies in the convolution since $g$ is integrable and $\int_0^\infty e^{-xk}dk$ is finite. Evenness and $\int_0^\infty e^{-s}\cos(ks)ds=(1+k^2)^{-1}$ give the displayed formula and the probability kernel gives boundedness.
- [Weak maximum principle for harmonic functions](../maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md): if $w$ is a bounded difference with zero boundary data and $M=\sup|w|$, compare both $w$ and $-w$ on the half-disk of radius $R$ with $M\sqrt{2/R}\operatorname{Re}\sqrt{x+iy}$. The principal square root has nonnegative real part on the diameter and real part at least $\sqrt{R/2}$ on the semicircle. The maximum principle gives the comparison throughout the half-disk; sending $R$ to infinity at a fixed point proves uniqueness.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): at $x=0$ the Fourier integral still gives $g$ by dominated convergence. In the difference with $u(x,y)$ the spectral weight $(1-e^{-xk})/(1+k^2)$ is nonnegative, so the modulus is at most its value with $\cos(ky)=1$, reached at $y=0$. For each positive $x$ the differentiated integrand is locally dominated by $ke^{-xk/2}/(1+k^2)$. Consequently $-(\pi/2)\partial_x u(x,0)=\int_0^\infty e^{-xk}k/(1+k^2)\,dk$. For $0<x<1$ the integrals below $1$ and above $1/x$ are bounded uniformly (in the tail use $s=xk$). In between, replacing $k/(1+k^2)$ by $1/k$ costs at most $\int_1^\infty k^{-3}dk$, and replacing $e^{-xk}$ by $1$ then costs at most $\int_1^{1/x}x\,dk$. The remaining integral is $\log(1/x)$. Integrate the derivative estimate back to the continuous trace $u(0,0)=1$ to obtain the stated error.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=217), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The Fourier integral for these data is posed as an exercise in the Problems to §5.3, Problem 6, printed p. 207; see §5.3.3, (5.3.18)–(5.3.19), p. 200. The exact location of the uniform error and its logarithmic asymptotic are deductions here.
