# Fourier transforms of power caps on a Euclidean ball

For $a>0$, $d\ge1$ and real $\alpha>-1$, put $f(x)=(a^2-|x|^2)^\alpha$ inside the open ball $|x|<a$ in $\mathbb R^d$, and set $f=0$ elsewhere (also on the sphere). Use the forward transform $\widehat f(\xi)=\int e^{-ix\cdot\xi}f(x)\,dx$ without a prefactor. Write $\rho=|\xi|$, $\nu=d/2+\alpha$. Then $f\in L^1$ and, for $\rho>0$,

$$
\widehat f(\xi)=\pi^{d/2}a^{d+2\alpha}\Gamma(1+\alpha)\left(\frac{2}{a\rho}\right)^\nu J_\nu(a\rho).
$$

At $\xi=0$ the value is $\pi^{d/2}a^{d+2\alpha}\Gamma(1+\alpha)/\Gamma(1+\nu)$. Order $\alpha=0$ gives the indicator of the ball and $\alpha=1$ gives its quadratic cap. For $\alpha\ge0$, the inverse Fourier kernel of the ball multiplier $(1-|\xi|^2/a^2)^\alpha$ inside the ball and zero elsewhere is $(2\pi)^{-d}a^{-2\alpha}\widehat f$, since $f$ is even.

## Depends on

- [Fourier eq integral](fourier-eq-integral.md): the phase is in angular frequency; no factors of $2\pi$ enter the forward integral.
- [Bessel function of the first kind](../../../special-functions/bessel-functions/bessel-j.md): $J_\nu$ is the Bessel series of the first kind. We only evaluate it at a positive argument in the formula; the zero-frequency value is stated separately.

## Proof depends on

- [The beta integral in terms of the gamma function](../../../special-functions/gamma-function/gamma-beta-relation.md): rotate $\xi$ to $\rho e_1$ and set $x=au$, producing a factor $a^{d+2\alpha}$. On the unit ball the even moment $M_k=\int u_1^{2k}(1-|u|^2)^\alpha\,du$ equals $\pi^{(d-1)/2}\Gamma(k+1/2)\Gamma(\alpha+1)/\Gamma(k+\nu+1)$. Indeed, integrating out each of the last $d-1$ variables in turn uses $\int_{-\sqrt A}^{\sqrt A}(A-v^2)^s\,dv=A^{s+1/2}\mathrm B(1/2,s+1)$ with $s>-1$. The remaining integral is $\mathrm B(k+1/2,\alpha+(d+1)/2)$ by squaring the first coordinate. The gamma factors telescope. This also covers $d=1$ with no transverse integrations, and $k=0$ proves integrability and the value at the origin.
- [Recurrence of the gamma function](../../../special-functions/gamma-function/gamma-function-recurrence.md): expand the cosine in the rotated transform. The odd sine part vanishes by symmetry. The power series can be integrated against the cap since its absolute term sum on $|u|<1$ is bounded by $e^{a\rho}$ and $M_0<\infty$. Using $\Gamma(k+1/2)/(2k)!=\sqrt\pi/(4^k k!)$ from the gamma recurrence and the Gaussian value at $1/2$, the sum after dividing by $\pi^{d/2}a^{d+2\alpha}\Gamma(1+\alpha)$ becomes $\sum_{k\ge0}[-(a\rho)^2/4]^k/(k!\Gamma(k+\nu+1))$. At positive frequency this is $(2/(a\rho))^\nu J_\nu(a\rho)$, including when $\nu$ is negative.
- [Fourier Inv eq integral](fourier-inv-eq-integral.md): the inverse transform uses the opposite phase and the factor $(2\pi)^{-d}$. Reflection leaves the real radial cap unchanged; dividing by $a^{2\alpha}$ supplies the unit-height multiplier.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=207), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Finding the transforms for the ball and quadratic cap is posed as an exercise in the Problems to §§5.1–5.2, Problem 8(a,d), printed p. 197. The real-power extension and beta integral calculation are deductions; the forward normalization is stated above. Compare Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=216), §7.5, worked projection kernel (7.63)–(7.64) on printed p. 204, for the indicator case with the inverse-transform factor.
