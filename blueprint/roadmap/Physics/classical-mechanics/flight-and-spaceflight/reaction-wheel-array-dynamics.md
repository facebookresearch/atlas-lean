# Spacecraft attitude dynamics, topological obstructions, and momentum-exchange control

Three-dimensional spacecraft dynamics with a finite array of at least three axisymmetric
reaction wheels. The constant unit body axes are the columns of `Aw`; `Js` excludes the positive
axial rotor inertias, and `h` is axial rotor momentum relative to inertial space.

Time ranges over `ℝ`. The body rate is differentiable, `h' = τw`, and `R : ℝ → SO(3)` maps body
components to inertial components with `(R v)' = R (ω × v)` for every constant vector `v`.
Newton–Euler balance for `HB = Js ω + Aw h` is equivalent to the coupled wheel equations.
The transport identity holds for `HI = R HB`; under balance and identically zero external torque,
`HI` has zero derivative and is constant. With zero wheel torque the remaining wheel contribution
is the bias torque `-ω × (Aw h)`, which can vanish for aligned vectors.

## Sources

- F. L. Markley and J. L. Crassidis, *Fundamentals of Spacecraft Attitude Determination and Control*, Springer, 2014, Section 3.3.5, https://doi.org/10.1007/978-1-4939-0802-8; H. Schaub and J. L. Junkins, *Analytical Mechanics of Space Systems*, 4th edition, AIAA, 2018, Section 4.3, https://doi.org/10.2514/4.105210.
