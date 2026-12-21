# Reflected and transmitted displacement coefficients

For waves incident only from the right in the two-speed interface problem, let $c_1>0$ be the right speed, $c_2>0$ the left speed and $k>0$ the ratio in $u_x(0+,t)=k u_x(0-,t)$. Assume there is a time $t_0\in\mathbb R$ such that $F(t)=G(t)=H(t)=0$ for every $t<t_0$. For continuously differentiable profiles, given the incident displacement profile $F$, the reflected and transmitted profiles are respectively

$$G=\frac{c_2-kc_1}{c_2+kc_1}F,\qquad H=\frac{2c_2}{c_2+kc_1}F.$$

These coefficients multiply displacement profiles, not their squared amplitudes or energy fluxes.

## Depends on

- [One-sided profiles at a stationary wave interface](one-sided-profiles-at-a-stationary-wave-interface.md)

## Proof depends on

- [Profile trace equations at a two-speed interface](profile-trace-equations-at-a-two-speed-interface.md): differentiate continuity to get $H'=F'+G'$, then solve the two linear equations for the outgoing derivatives.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): integrate the derivative identities on each finite time interval for continuously differentiable profiles, fixing the additive constants by the zero-before-incidence convention.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=81), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.6.1, Example 2.6.5, coefficients for the reflected and refracted profiles following (a)–(b), and the no-outgoing-wave regions in its characteristic diagram, p. 71.
