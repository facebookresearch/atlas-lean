# Exterior potential from the total volume mass

In dimension $n\ge3$, suppose a radial volume density $F$ is supported inside the closed ball of radius $R$. On the exterior $r\ge R$ its normalized Newtonian potential is that of its total volume mass placed at the origin. In radial variables it is

$$U(r)=-\frac{r^{2-n}}{n-2}\int_0^R s^{n-1} F(s)\,ds.$$

The full mass is $\sigma_n\int_0^R s^{n-1}F(s)\,ds$, not just that one-dimensional integral.

## Depends on

- [Newtonian volume potential of a radial source](newtonian-volume-potential-of-a-radial-source.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): polar integration of the radial density gives its volume mass, including the sphere area.
- [Radial harmonic profile of an exterior volume potential](radial-harmonic-profile-of-an-exterior-volume-potential.md): gives the exterior power law and eliminates the additive constant by normalization at infinity.
- [Exterior radial coefficient from spherical flux](exterior-radial-coefficient-from-spherical-flux.md): determines the power-law coefficient from the full volume mass.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=269), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §7.3.1, radial exterior profile at the bottom of p. 258, flux computation and (7.3.2), Theorem 7.3.1(i), p. 259; §7.2.1, (7.2.2), p. 251. The verification of the exterior radial harmonic profile is posed as an exercise in Exercise 7.3.1, p. 259; the conclusion is stated in the text and in the theorem.
- Pinned Mathlib's [radial integral for additive Haar measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L297-L298) gives the radial volume factor; for Euclidean volume the constant is $n$ times the unit-ball volume, namely $\sigma_n$ (Ivrii, p. 255). This is a proof input, not the shell theorem.
