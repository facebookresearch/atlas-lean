# Kepler's equation has a unique solution and gives the time on an elliptic orbit

This node covers Kepler's equation for elliptic two-body motion. For every eccentricity $e \in [0, 1)$ and mean anomaly $M \in \mathbb{R}$
the equation $E - e\sin E = M$ has exactly one solution $E \in \mathbb{R}$; it depends real-analytically on $(M, e)$ and $E - M$ is $2\pi$-periodic
in $M$. For the Kepler problem $\ddot r = -\mu r/|r|^3$, $\mu > 0$, with negative energy, nonzero angular momentum $r \times \dot r \ne 0$ (so the orbit is a
nondegenerate ellipse with eccentricity $e \in [0, 1)$ and semimajor axis $a$), the position in orbital-plane coordinates centered at the attracting
focus with the first axis toward periapsis is $r = a(\cos E - e,\ \sqrt{1 - e^2}\sin E)$, where $E$ solves Kepler's equation with $M = n(t - t_p)$, $n = \sqrt{\mu/a^3}$ and $t_p$ a
time of periapsis passage.

## Depends on

- [Analyticity at a point](../../../calculus-in-normed-spaces/analytic-maps/analytic-maps-on-normed-spaces/a-convergent-local-multilinear-expansion.md): local power series in the two real parameters.
- [Functions with a period](../../../../Algebra/algebraic-identities/functions-with-a-period/statement.md): periodicity of the correction $E-M$.
- [Inverse-square field](../../../../Physics/classical-mechanics/gravitation-and-orbits/lipschitz-bounds-for-the-inverse-square-field/inverse-square-field.md): the acceleration uses the inward sign.
- [Specific energy](../../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/specific-energy.md) and [the semimajor axis defined by energy](../../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/semi-major-axis.md).
- [Eccentricity](../../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/eccentricity.md): the length of the eccentricity vector.
- [Orbit-plane frame](../../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/spatial-state.md): the spatial coordinates of a planar state.

## Proof depends on

- [Real coordinates](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md) and [modulus](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md) of the complex exponential: the unit-circle parametrization.
- [Derivative of the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md) and [chain rule](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): differentiation with respect to anomaly and time.
- [Intermediate value theorem](../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): existence of a real root.
- [Mean value theorem](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): strict increase and control of the root under parameter changes.
- [Equality of unit-circle exponentials](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/equality-of-unit-circle-exponentials.md): the anomaly shift by $2\pi$.
- [Holomorphic implicit function theorem](../../../complex-analysis/several-complex-variables/zero-sets-of-holomorphic-functions/a-holomorphic-zero-set-as-a-graph-in-prescribed-coordinates.md): a local graph over the two parameters.
- [Analyticity of holomorphic maps of several variables](../../../complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md): a convergent expansion of the implicit function.
- [Bounds on eccentricity and semimajor axis](../../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/eccentricity-lt-one-and-semi-major-axis.md): the parameter range for a bound nonradial state.
- [Eccentricity–energy identity](../../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/eccentricity-sq.md) and [vis-viva equation](../../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/vis-viva.md): angular momentum and speed at the initial state.
- [Principal argument](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-argument.md): selection of the initial anomaly for a noncircular orbit.
- [Circular-state criterion](../../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/eccentricity-vector-eq-zero-iff.md): transverse velocity when $e=0$.
- [Lipschitz estimate for the inverse-square field](../../../../Physics/classical-mechanics/gravitation-and-orbits/lipschitz-bounds-for-the-inverse-square-field/inverse-square-field-lipschitz-exterior.md): control of the acceleration away from the centre.
- [Tube estimate for trajectories](../../existence-and-uniqueness-of-solutions/gronwall-inequality/tube-bootstrap.md): uniqueness for matching initial states with zero residual.

## Expansion

- Prove that if a real function $f \colon \mathbb{R} \to \mathbb{R}$ satisfies $f'(x) > 0$ for every $x \in \mathbb{R}$, then $f$ is strictly monotone on $\mathbb{R}$ (The mathlib Community, 2026, `strictMono_of_deriv_pos`).
- Prove that every strictly monotone function on a linearly ordered domain is injective (The mathlib Community, 2026, `StrictMono.injective`).
- Prove that for a real-valued function $f$ continuous on a closed real interval $[a, b]$ with $a \le b$, every value in $[f(a), f(b)]$ lies in $f([a, b])$ (The mathlib Community, 2026, `intermediate_value_Icc`).
- Let $E$, $F$ and $G$ be real Banach spaces. Prove that for maps `leftFun` from $E$ to $F$ and `rightFun` from $E$ to $G$ with surjective strict Fréchet derivatives at a point `pt` whose kernels are complementary subspaces of $E$ (`ImplicitFunctionData`), the pair map $E\to F\times G$ has a local inverse near `pt`, and the function obtained from this inverse by fixing the first output at `leftFun pt`, called `implicitFunction (leftFun pt)`, is strictly differentiable at `rightFun pt` (The mathlib Community, 2026, `ImplicitFunctionData.hasStrictFDerivAt_implicitFunction_fderiv`).

A good expansion proves existence and uniqueness from strict monotonicity of $E \mapsto E - e\sin E$ (its derivative is at least
$1 - e > 0$), analyticity from the implicit function theorem, and then verifies the parametrization against the equations of motion. The
circular case $e = 0$ is included. Parabolic and hyperbolic time equations are separate nodes.

## Sources

- R. R. Bate, D. D. Mueller, J. E. White and W. W. Saylor, *Fundamentals of Astrodynamics*, 2nd edition, Dover, 2020, for Kepler's equation and time of flight.
- J. E. Prussing and B. A. Conway, *Orbital Mechanics*, 2nd edition, Oxford University Press, 2013, for elliptic orbit timing.
- The mathlib Community (2026), [`strictMono_of_deriv_pos`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/MeanValue.lean#L389 "strictMono_of_deriv_pos").
- The mathlib Community (2026), [`StrictMono.injective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Monotone/Basic.lean#L414 "StrictMono.injective").
- The mathlib Community (2026), [`intermediate_value_Icc`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/IntermediateValue.lean#L586 "intermediate_value_Icc").
- The mathlib Community (2026), [`ImplicitFunctionData.hasStrictFDerivAt_implicitFunction_fderiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Implicit.lean#L221 "ImplicitFunctionData.hasStrictFDerivAt_implicitFunction_fderiv").
