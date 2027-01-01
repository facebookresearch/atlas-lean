# Changing the base point translates the forcing phase and rescales the integral

Let $a$ lie on a nonconstant homoclinic trajectory of the unperturbed planar field and $b=\Phi(u,a)$ be another point reached after orbit time $u$. For periodic forcing in the phase-minus-offset convention, the two homoclinic Melnikov functions satisfy

$$M_b(t_0)=\exp\!\left(\int_0^u\operatorname{div}f(\Phi(r,a))\,dr\right) M_a(t_0+u).$$

The factor is positive and does not depend on $t_0$. Rechoosing the base point thus translates the zeros without changing whether a zero is simple.

## Depends on

- [Homoclinic Melnikov integral with a phase shift](homoclinic-melnikov-integral.md)
- [Maximal MFlow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md)
- [Divergence of a vector field](../../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Accumulated divergence along a homoclinic orbit](accumulated-divergence-along-a-homoclinic-orbit.md)

## Expansion

The accumulated divergence isolates the quantity used in both the Melnikov weight in (13.22) and the base-point multiplier in (13.23). To complete Problem 13.2 (Teschl, §13.3, p. 337), show how this quantity changes when the orbit-time origin moves and justify the resulting substitution over the full real line.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=348), AMS GSM 140, §13.3, p. 337, (13.22)–(13.23), including the stated change of base point. Its proof is posed as an exercise in Problem 13.2. Pinned Mathlib’s [interval translation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L959) covers translation of finite integration intervals only.
