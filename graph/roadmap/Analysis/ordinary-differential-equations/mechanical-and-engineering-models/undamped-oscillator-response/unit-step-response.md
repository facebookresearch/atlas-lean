# Unit-step response of an undamped oscillator

Let $\omega>0$ be the natural angular frequency. A unit input applied from time zero to an undamped oscillator initially at rest at the origin gives the initial-value problem

$$
x''+\omega^2 x=1,\qquad x(0)=x'(0)=0.
$$

Its displacement at time $t\geq 0$ is

$$
x(t)=\frac{1-\cos(\omega t)}{\omega^2}.
$$

## Depends on

- [Mass–spring–damper as a damped harmonic oscillator](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/mass-spring-damper.md)
- [Natural angular frequency of the forced-oscillator convention](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/atlas-natural-frequency.md)
- [Initial position and velocity on the one-dimensional line](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/initial-conditions.md)

## Proof depends on

- [Transfer function of an undamped oscillator](transfer-function-of-an-undamped-oscillator.md)

## Expansion

- Prove that the Laplace transform of the constant function $1$ is $1/s$ for $s>0$ (Lebl, 2026, §6.1.1, Example 6.1.1, p. 294).
- Prove that for $\omega>0$ the Laplace transform of $\cos(\omega t)$ is $s/(s^2+\omega^2)$ for $s>0$ (stated without proof in Lebl, 2026, §6.1.1, Table 6.1, p. 295).
- Prove that the Laplace transform is linear: if $f$ and $g$ have Laplace transforms at $s$ and $A,B$ are constants, then $\mathcal L\{Af+Bg\}(s)=A\,\mathcal L\{f\}(s)+B\,\mathcal L\{g\}(s)$ (stated without proof in Lebl, 2026, §6.1.1, Theorem 6.1.1, p. 295).
- Prove that if $f$ and $g$ are continuous functions of exponential order on $[0,\infty)$ and $\mathcal L\{f\}(s)=\mathcal L\{g\}(s)$ for all $s$ greater than some constant, then $f(t)=g(t)$ for all $t\geq 0$ (stated without proof in Lebl, 2026, §6.1.2, Theorem 6.1.3, p. 297).
- Prove that the inverse Laplace transform is linear on continuous functions of exponential order: if $\mathcal L\{f\}=F$ and $\mathcal L\{g\}=G$ for such $f,g$ and $A,B$ are constants, then $\mathcal L^{-1}\{AF+BG\}=A\,\mathcal L^{-1}\{F\}+B\,\mathcal L^{-1}\{G\}$ (stated without proof in Lebl, 2026, §6.1.3, p. 297).

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., version 6.11 (May 18, 2026), §6.2.4, Example 6.2.3, p. 304 (constant input); §6.1.1, Example 6.1.1, p. 294, and Table 6.1, p. 295 (transform pairs); §6.1.3, p. 297 (inversion).
