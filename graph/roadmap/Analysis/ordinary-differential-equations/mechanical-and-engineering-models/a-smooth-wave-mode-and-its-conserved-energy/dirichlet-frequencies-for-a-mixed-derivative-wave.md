# Dirichlet frequencies for a wave equation with a mixed derivative

For $a\in\mathbb R$, consider the scalar equation $u_{tt}-2a u_{tx}-u_{xx}=0$ on $0<x<\pi$ with $u(0,t)=u(\pi,t)=0$. A nonzero classical solution of the form $u(x,t)=e^{ikt}X(x)$, with $k\in\mathbb C$, exists exactly for the frequencies

$$
k=\pm\frac{n}{\sqrt{1+a^2}},\qquad n=1,2,\ldots.
$$

For each signed frequency the spatial profiles form a complex line. The corresponding waves are $C e^{ik(t-ax)}\sin(nx)$, $C\in\mathbb C$. There is no zero-frequency mode. This classifies time-harmonic scalar modes, not expansions of arbitrary initial data.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): a classical spatial profile has two continuous derivatives up to the endpoints, with the fixed zero boundary values.

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md): putting $u=e^{ikt}X$ in the PDE gives $X^{\prime\prime}+2iakX^{\prime}+k^2X=0$. Set $X=e^{-iakx}Y$. The first-derivative terms cancel and the remaining equation is $-Y^{\prime\prime}=(1+a^2)k^2Y$. The exponential factor never vanishes, so the two endpoint conditions remain Dirichlet.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): let $\lambda=(1+a^2)k^2$. Integrating the derivative of $\overline Y Y^{\prime}$ and using the zero endpoint values yields $\lambda\int_0^\pi|Y|^2=\int_0^\pi|Y^{\prime}|^2$. For a nonzero profile this forces $\lambda>0$: equality would make $Y$ constant and hence zero. In particular both possible $k$ are real.
- [Dirichlet eigenvalues of $-y'' = \lambda y$ on $[0, \pi]$](../../dirichlet-eigenvalues-eq-nat-sq.md): the Dirichlet problem has $\lambda=n^2$ for a positive integer $n$. Write $r=\sqrt\lambda>0$. Choose a linear combination of $\cos(rx)$ and $\sin(rx)$ matching $Y(0)$ and $Y'(0)$. Its difference $Z$ from $Y$ satisfies $Z''=-r^2 Z$ with zero initial data. Since $(|Z'|^2+r^2|Z|^2)'=2\operatorname{Re}(\overline{Z'}(Z''+r^2 Z))=0$, this difference vanishes identically. Vanishing at zero removes the cosine and vanishing at $\pi$ forces $\sqrt\lambda=n$. This argument applies separately to the real and imaginary parts and gives the one-dimensional complex profile space. Undoing the exponential change yields the stated waves, which satisfy both traces and the PDE directly.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=252), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 6.B, Example 6.B.1, printed pp. 242–243. Equations (6.B.1)–(6.B.5) give the wave equation and its scalar frequency problem; the exponential spatial factor is used in (6.B.9). The signed frequencies and classification for every real $a$ are derived here from (6.B.4)–(6.B.5).
