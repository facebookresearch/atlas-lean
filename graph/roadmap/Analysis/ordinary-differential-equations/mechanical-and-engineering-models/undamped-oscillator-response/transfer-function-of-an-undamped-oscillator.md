# Transfer function of an undamped oscillator

Let $\omega>0$ be the natural angular frequency of an undamped oscillator. For input $f$ and displacement $x$, take

$$
x''+\omega^2 x=f,\qquad x(0)=x'(0)=0.
$$

Its transfer function is

$$
H(s)=\frac{1}{s^2+\omega^2}.
$$

Thus at real $s$ in the domain of the transformed equation, the one-sided Laplace transforms $X$ of $x$ and $F$ of $f$ satisfy $X(s)=H(s)F(s)$.

## Depends on

- [Transfer function of a scalar constant-coefficient ODE](transfer-function-of-a-scalar-ode.md)
- [Mass–spring–damper as a damped harmonic oscillator](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/mass-spring-damper.md)
- [Natural angular frequency of the forced-oscillator convention](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/atlas-natural-frequency.md)
- [Initial position and velocity on the one-dimensional line](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/initial-conditions.md)
- [The one-sided Laplace transform](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace.md)
- [Convergence of the Laplace transform](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace-convergent.md): the absolute-convergence convention for the linked integral.

## Proof depends on

- [Laplace transform of a derivative](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace-transform-of-a-derivative.md)

## Expansion

- Prove that if $g$ is twice continuously differentiable on $[0,\infty)$ and $g$ and $g'$ are of exponential order, then $\mathcal L\{g''\}(s)=s^2\mathcal L\{g\}(s)-s\,g(0)-g'(0)$ for all sufficiently large $s$ (stated without proof in Lebl, 2026, §6.2.1, Table 6.2, p. 300).
- Prove that the Laplace transform is [linear](../../../../Algebra/modules/linear-map.md): if $f$ and $g$ have Laplace transforms at $s$ and $A,B$ are constants, then $\mathcal L\{Af+Bg\}(s)=A\,\mathcal L\{f\}(s)+B\,\mathcal L\{g\}(s)$ (stated without proof in Lebl, 2026, §6.1.1, Theorem 6.1.1, p. 295).

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., version 6.11 (May 18, 2026), §§2.4.1–2.4.2, pp. 96, 98 (positive mass and stiffness, natural angular frequency); §6.2.4, Example 6.2.3, p. 304 (transfer function), using §6.2.1, Table 6.2, p. 300.
