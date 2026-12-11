# Arc length under increasing reparametrization

Let $\gamma:[a,b]\to\mathbb C$ be a piecewise smooth path, and let $\tau:[c,d]\to[a,b]$ be increasing, onto and piecewise smooth. Then $\gamma\circ\tau$ has the same length as $\gamma$. In terms of the speeds of the two parametrizations, this says

$$
\int_c^d |(\gamma\circ\tau)'(u)|\,du
=\int_a^b |\gamma'(t)|\,dt,
$$

where each integral is summed over the smooth pieces.

## Depends on

- [Piecewise smooth path in the complex plane](piecewise-smooth-plane-path.md)
- [Length of a $C^1$ curve](../../../real-functions/multivariable-calculus/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)
- [Path Length](../../../../ComputerScience/not-yet-classified/robust-feasibility/path-length.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md): surjectivity of the parameter change.
- [Curve Reparameterization](../../../../ComputerScience/computational-geometry/curve-similarity/curve-reparameterization.md): the underlying endpoint-preserving change of parameter after rescaling to the unit interval; here the change is also piecewise smooth.

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): applied to the real coordinate functions.

## Expansion

Attach the interval substitution rule of Beck et al., Theorem A.0.6, used with the chain rule in Exercise 4.5.9.

## Related topics

- [Change of variables in the Lebesgue integral on the line](../../../real-functions/integration/change-of-variables-on-an-interval.md): the Lebesgue-integral substitution rule on the line.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/papers/complex.pdf), ed. 1.6 (August 2025), §4.1, the reparametrization convention before Proposition 4.1.3 and Definition 4.1.5, p. 62; the proof is posed as an exercise in §4.5, Exercise 4.5.9, p. 76; Appendix A, Theorem A.0.6, p. 158.
