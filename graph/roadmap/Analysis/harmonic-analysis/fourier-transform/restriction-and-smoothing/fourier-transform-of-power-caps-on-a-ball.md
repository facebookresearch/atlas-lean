# Fourier transforms of power caps on a Euclidean ball

For $a>0$, $d\ge1$ and real $\alpha>-1$, put $f(x)=(a^2-|x|^2)^\alpha$ inside the open ball $|x|<a$ in $\mathbb R^d$, and set $f=0$ elsewhere (also on the sphere). Use the forward transform $\widehat f(\xi)=\int e^{-ix\cdot\xi}f(x)\,dx$ without a prefactor. Write $\rho=|\xi|$, $\nu=d/2+\alpha$. Then $f\in L^1$ and, for $\rho>0$,

$$
\widehat f(\xi)=\pi^{d/2}a^{d+2\alpha}\Gamma(1+\alpha)\left(\frac{2}{a\rho}\right)^\nu J_\nu(a\rho).
$$

At $\xi=0$ the value is $\pi^{d/2}a^{d+2\alpha}\Gamma(1+\alpha)/\Gamma(1+\nu)$. Order $\alpha=0$ gives the indicator of the ball and $\alpha=1$ gives its quadratic cap. For $\alpha\ge0$, the inverse Fourier kernel $\check m(x)=(2\pi)^{-d}\int e^{ix\cdot\xi}m(\xi)\,d\xi$ of the ball multiplier $m(\xi)=(1-|\xi|^2/a^2)^\alpha$ for $|\xi|<a$, $m(\xi)=0$ elsewhere, is $(2\pi)^{-d}a^{-2\alpha}\widehat f$, since $f$ is even.

## Depends on

- [Fourier eq integral](fourier-eq-integral.md)
- [Fourier Inv eq integral](fourier-inv-eq-integral.md)
- [Bessel function of the first kind](../../../special-functions/bessel-functions/bessel-j.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [The beta integral in terms of the gamma function](../../../special-functions/gamma-function/gamma-beta-relation.md)
- [Recurrence of the gamma function](../../../special-functions/gamma-function/gamma-function-recurrence.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

A good expansion links:

- a page for the integral of a power cap over a ball, $\int_{|v|^2<A}(A-|v|^2)^s\,dv=\pi^{n/2}\Gamma(s+1)A^{s+n/2}/\Gamma(s+n/2+1)$ for $A>0$, integer $n\ge 1$ and $s>-1$;
- a page for the even moments $\int_{|u|<1}u_1^{2k}(1-|u|^2)^\alpha\,du$ in terms of the gamma function;
- a page for $\Gamma(1/2)=\sqrt\pi$ and $\Gamma(k+1/2)/(2k)!=\sqrt\pi/(4^kk!)$;
- a page reducing the Fourier transform of a radial integrable function to the direction $e_1$ by a rotation;
- [The beta integral in terms of the gamma function](../../../special-functions/gamma-function/gamma-beta-relation.md) and the series definition of the [Bessel function of the first kind](../../../special-functions/bessel-functions/bessel-j.md).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=207), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), for the setting: the problem of finding the multidimensional Fourier transforms of the indicator of a ball and of the quadratic cap $a^2-|x|^2$ on it, posed as an exercise in the Problems to §§5.1–5.2, Problem 8(a,d), printed p. 197. The page uses its own normalization of the transform, stated above. The main result is derived here.
