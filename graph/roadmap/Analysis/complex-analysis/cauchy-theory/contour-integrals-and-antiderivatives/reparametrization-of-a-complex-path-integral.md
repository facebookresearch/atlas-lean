# Invariance of the complex integral under increasing reparametrization

Let $\gamma:[a,b]\to\mathbb C$ be piecewise smooth, and let $f$ be a complex-valued function continuous on the image of $\gamma$. If $\tau:[c,d]\to[a,b]$ is an increasing piecewise smooth surjection, then the path $\sigma=\gamma\circ\tau$ satisfies

$$
\int_\sigma f(z)\,dz=\int_\gamma f(z)\,dz.
$$

## Depends on

- [Piecewise smooth path in the complex plane](piecewise-smooth-plane-path.md)
- [Complex integral along a piecewise smooth path](integral-on-a-piecewise-smooth-plane-path.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md): surjectivity of the parameter change.
- [Curve Reparameterization](../../../../ComputerScience/computational-geometry-and-graphics/proximity-and-geometric-algorithms/curve-similarity/part-01/curve-reparameterization.md): the underlying endpoint-preserving change of parameter after rescaling to the unit interval; here the change is also piecewise smooth.

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): applied to the real coordinate functions on each smooth piece.

## Expansion

Attach the interval substitution rule for a continuous real integrand on each smooth piece.

## Related topics

- [Change of variables in a complex line integral](curve-integral-map-eq-comp-mul-deriv.md): change of the plane variable rather than of the time parameter.
- [Change of variables in the Lebesgue integral on the line](../../../real-functions/integration/change-of-variables-on-an-interval.md)

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §4.1, Proposition 4.1.3 and the preceding convention, p. 62; §4.5, Exercise 4.5.9, p. 76; Appendix A, Theorem A.0.6, p. 158.
- Dan Romik, *Complex Analysis Lecture Notes*, May 14, 2020, §5, pp. 13–15 (equivalent parametrizations of piecewise continuously differentiable curves and the change of variable for their contour integrals, immediately before Exercise 5).
- David R. Wilkins, Course 214 (second semester 2008), §4.1, Lemma 4.1, p. 43 (increasing substitution on one continuously differentiable piece), and p. 44 (summing over pieces).
