# Stationarity determines the free boundary equation

Let $u$ be a smooth admissible field for the scalar bulk and surface functional. Use the inward normal $\nu$ on the free patch $\Gamma$. Then stationarity for all smooth directions vanishing on $\Sigma$ is equivalent to the pair of equations

$$L_z-\operatorname{div}_x L_p=0\quad\text{in }\Omega,\qquad M_z-L_p\cdot\nu=0\quad\text{on }\Gamma.$$

Here $L_z,L_p$ are evaluated at the field and its gradient, and $M_z$ at its trace. Fixing $u$ on $\Sigma$ does not impose the natural boundary equation there.

## Depends on

- [Scalar domain functional with a free boundary term](scalar-domain-functional-with-a-free-boundary-term.md)
- [Stationarity with fixed values on part of the boundary](stationarity-with-fixed-values-on-part-of-the-boundary.md)
- [Divergence of a vector field](../../../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)
- [Partial derivative on Euclidean coordinate space](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)
- [Is Outward Unit Normal](../../../../../Biology/population-dynamics/species-interactions-and-chemostats/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md): reverse the outward normal for this convention.

## Proof depends on

- [First variation with inward normal and surface energy](first-variation-with-inward-normal-and-surface-energy.md)
- [Smooth cutoffs on `ℝⁿ`](../../../../../Probability/stochastic-calculus/fokker-planck-equation/exists-cutoff.md): a translated and sufficiently rescaled nonnegative cutoff tests a fixed sign in an interior neighborhood, or has positive trace on a free boundary neighborhood disjoint from the prescribed part.

## Expansion

Attach a boundary-localization justification for the arbitrariness of variations on the free patch used in §10.4.1, p. 310; Lemma 10.3.1, p. 308, proves the interior volume test, not its boundary-trace counterpart.

## Related topics

- [Horn–Schunck optical flow](../horn-schunck-optical-flow.md): a different quadratic functional with a zero normal derivative on the whole smooth boundary.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=321), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.4.1, Theorem 10.4.1, (10.4.1), (10.4.4)–(10.4.6), pp. 310–311; interior test in Lemma 10.3.1 and (10.3.6), p. 308.
