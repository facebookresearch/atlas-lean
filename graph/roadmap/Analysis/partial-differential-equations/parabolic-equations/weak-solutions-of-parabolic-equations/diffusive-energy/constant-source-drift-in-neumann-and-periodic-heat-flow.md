# Constant-source drift in Neumann and periodic interval heat flow

Let $L,k>0$ and $p\in\mathbb R$. Let $u$ solve $u_t=ku_{xx}+p$ on $0<x<L$ with either homogeneous Neumann conditions $u_x(0,t)=u_x(L,t)=0$, or periodic conditions on both $u$ and $u_x$. Assume the solution is continuous up to its continuous initial temperature $g$ and has continuous time and first two spatial derivatives up to the endpoints at positive times. Put $\bar g=L^{-1}\int_0^L g(x)\,dx$. Then the spatial mean is exactly $\bar g+pt$, and

$$\sup_{0\le x\le L}|u(x,t)-pt-\bar g|=O(e^{-k\omega^2t})\qquad(t\to\infty),$$

where $\omega=\pi/L$ for the Neumann conditions and $\omega=2\pi/L$ for the periodic conditions. Thus it is the constant mode that grows when $p\ne0$, not the differences between temperatures. The periodic case includes matching initial endpoint values.

## Depends on

- [Continuous derivatives up to the boundary](../../../../potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md): the spatial derivatives in the boundary conditions are continuous traces from the interval.

## Proof depends on

- [Parameter derivative of a fixed-interval integral](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md): subtract $pt$ to get a homogeneous solution $w$. In the periodic case take $T=L$; in the Neumann case extend $w$ evenly about $0$ and $L$ to a periodic function of period $T=2L$. The vanishing slopes make the extended first derivative continuous and the even second derivatives agree at the joins. In either case put $\omega=2\pi/T$ and $a_n(t)=T^{-1}\int_0^T w(x,t)e^{-in\omega x}\,dx$. Differentiate in $t$ at positive times and integrate twice by parts; periodicity cancels both boundary terms. Thus $a_n^\prime=-k n^2\omega^2a_n$, including $a_0^\prime=0$. Continuity at zero gives $a_0(0)=\bar g$ also for the even extension.
- [Fourier coefficients determine a continuous function](../../../../harmonic-analysis/fourier-series/fourier-coefficients/uniqueness-of-fourier-coefficients/eq-of-fourier-coeff-eq.md): $a_n(t)=a_n(0)e^{-kn^2\omega^2t}$ and $|a_n(0)|\le\|g\|_\infty$. For each $t>0$, the exponential decay gives an absolutely uniformly convergent series $\sum_{n\in\mathbb Z}a_n(t)e^{in\omega x}$. Termwise integration and orthogonality show it has the same coefficients as $w$; uniqueness identifies them. For $t\ge1$ its nonconstant terms have total modulus at most $2\|g\|_\infty e^{-k\omega^2t}\sum_{n\ge1}e^{-k\omega^2(n^2-1)}$. The finite constant is independent of space and time, giving the uniform estimate.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=222), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §§6.1.3–6.1.4, printed pp. 212–213, (6.1.21), (6.1.24)–(6.1.25) and the text specifying constant forcing and zero boundary slopes in the reduction. The statement here is restricted to the constant source, with the homogeneous Neumann or periodic conditions.
