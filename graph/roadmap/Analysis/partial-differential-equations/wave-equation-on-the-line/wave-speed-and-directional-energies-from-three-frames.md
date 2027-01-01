# Wave speed and directional energies from three frames

On the real line let $u_{tt}=c^2u_{xx}$ in the sense of distributions, with unknown constant $c>0$. Use real finite-energy waves: the displacement has a locally absolutely continuous initial representative with derivative in $L^2(\mathbb R)$, the initial velocity is in $L^2(\mathbb R)$, and the spatial and time derivatives of the solution are continuous in time into $L^2$. The displacement itself need not decay at infinity. At times $0,T,2T$, with $T>0$ known, the observations are the full spatial energy densities

$$e_j(x)=\tfrac12\big(u_t(x,jT)^2+c^2u_x(x,jT)^2\big),\qquad j=0,1,2.$$

These are calibrated energy **densities**, not the integrated energies and not signed displacement samples. They are nonnegative $L^1$ functions; all profile identities are up to null sets. Write $\tau_a f(x)=f(x-a)$. Unless all frames are zero, they identify $c$ and the two nonnegative directional energy profiles $f,g$ for which

$$e_j=\tau_{ja}f+\tau_{-ja}g,\qquad a=cT.$$

**Speed and range test.** Use $\widehat E(\xi)=\int e^{-i\xi x}E(x)\,dx$. Reject unless the frames are nonnegative and have the same finite integral. If that integral vanishes, every $c>0$ works, both directional energies vanish, and the displacement is an arbitrary constant. Otherwise compute

$$a^2=\lim_{\xi\to0,\ \xi\ne0}\frac{2}{\xi^2}\left(1-\frac{\widehat e_0(\xi)+\widehat e_2(\xi)}{2\widehat e_1(\xi)}\right).$$

Require a finite positive real limit and take its positive square root. No finite first or second spatial moment is assumed. For this $a$ set

$$D=e_0-\tau_a e_1,\qquad f=\sum_{m=0}^{\infty}\tau_{2ma}D,\qquad g=e_0-f.$$

The sum converges absolutely in $L^1$ on every bounded interval. Require $0\le f\le e_0$ and $e_2=\tau_{2a}f+\tau_{-2a}g$. These tests are necessary and sufficient. With speed already known, only the first two frames are required: take that $a$, perform the same sum and positivity check, and omit the checks involving $e_2$.

**All initial wave data.** For any independent measurable signs $\sigma,\eta$ on the positive sets of $f,g$, put $r=\sigma\sqrt f$, $l=\eta\sqrt g$, with zero values on the respective zero sets. The complete possibilities are $u_t(\cdot,0)=r+l$ and $u_x(\cdot,0)=(l-r)/c$; integration leaves precisely an additive displacement constant. In contrast, if the speed is not given, two frames can be identical for waves of **any prescribed finite list of different positive speeds**, with common nonzero smooth compactly supported energy frames.

**Sharp support dependence at known speed.** Suppose two feasible records have the same first frame supported in an interval of length $D_0>0$, and the speed $c$ is fixed. Then

$$\|f-\tilde f\|_1=\|g-\tilde g\|_1\le \tfrac12\left\lceil\frac{D_0}{2cT}\right\rceil\|e_1-\tilde e_1\|_1.$$

This is the optimal constant even for smooth nonnegative energy frames. Without a common bound on support length there is no uniform modulus of inverse continuity, even on unit-mass records with the first frame known exactly, and even for smooth strictly positive profiles. The estimate concerns the directional densities, not the unobservable signs or stability of the speed formula.

## Depends on

- [Wave Energy](../riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-energy.md): the integrand of the wave energy in dimension one, with its factor $1/2$.
- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): the locally absolutely continuous initial displacement.
- [Fourier integral at an inverse continuous character](../../harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md): with $G=\mathbb R$ and the character $x\mapsto e^{i\xi x}$, the transform $\widehat E$ in the speed test.

## Proof depends on

- [D'Alembert's formula for the wave equation on the line](d-alembert-s-formula.md): the characteristic amplitudes travel to the right and to the left.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): integration by parts for the travelling profiles, and displacements up to a constant.
- [Almost-everywhere differentiation of an indefinite integral](../../../MeasureTheory/differentiation-of-measures/real-line-differentiation/ae-has-deriv-at-integral-iic.md): the primitives of the amplitudes have the amplitudes as derivatives almost everywhere.

## Expansion

- Transport of a continuous $L^2$-valued distributional solution of $w_t+\kappa w_x=0$ by translation.
- Continuity of translation in $L^2$, and the translation rule and continuity of the Fourier transform of an integrable function.
- Distributional derivatives of $h(x+\kappa t)$ for a locally integrable or locally absolutely continuous $h$.
- The characteristic variables and travelling profiles (Ivrii, §2.3.2, (2.3.2)–(2.3.7), printed p. 46).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=56), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.3.2, (2.3.2)–(2.3.7), printed p. 46, for the characteristic variables and the two traveling profiles; §2.7.1, (2.7.2)–(2.7.4), printed p. 88, for the energy density and flux conventions. The main result is derived here.
