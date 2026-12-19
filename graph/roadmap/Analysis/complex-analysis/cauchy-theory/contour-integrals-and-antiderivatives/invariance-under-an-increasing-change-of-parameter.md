# Invariance of the complex integral under increasing reparametrization

Let $\gamma:[a,b]\to\mathbb C$ be a piecewise smooth path on a closed real interval. Let $f$ be complex-valued and continuous on the image of $\gamma$. Suppose $\tau:[c,d]\to[a,b]$ is an increasing piecewise smooth surjection and put $\sigma=\gamma\circ\tau$. Then

$$
\int_\sigma f(z)\,dz=\int_\gamma f(z)\,dz.
$$

Here increasing means strictly increasing. A piecewise smooth parameter change is continuous and has a finite partition into pieces on whose interiors the derivative is continuous and nonzero, with finite one-sided limits at the ends of each piece. The limiting derivatives at a junction need not agree.

## Depends on

- [Piecewise smooth path in the complex plane](piecewise-smooth-plane-path.md)
- [Complex integral along a piecewise smooth path](integral-on-a-piecewise-smooth-plane-path.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md): the parameter change is one-to-one and onto.
- [Curve Reparameterization](../../../../ComputerScience/computational-geometry/curve-similarity/curve-reparameterization.md): the endpoint-preserving convention on the unit interval.
- [Partition of an interval](../../../real-functions/integration/riemann-stieltjes-and-gauge-integrals/riemann-integral/partition.md)

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): use the real coordinates of the path on each smooth piece.
- [Real interval substitution with an interior right derivative](real-interval-substitution-with-an-interior-right-derivative.md): apply separately to the real and imaginary parts of the parameter integrand.
- [Sum of oriented integrals over adjacent intervals](sum-of-oriented-integrals-over-adjacent-intervals.md): additivity under subdivision of each smooth piece.

## Related topics

- [Change of variables in a complex line integral](curve-integral-map-eq-comp-mul-deriv.md): change of the plane variable rather than the parameter.
- [Change of variables in the Lebesgue integral on the line](../../../real-functions/integration/change-of-variables-on-an-interval.md)

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/papers/complex.pdf#page=72), edition 1.6, August 2025, §1.4, Definition 1.4.11 and footnote 1, pp. 13–14, for smoothness; §4.1, (4.1), Definition 4.1.1 and footnote 1, pp. 60–61, for continuous integrands and the pieces; Proposition 4.1.3 and the preceding convention, p. 62, for invariance. See also §4.5, Exercise 4.5.9, p. 76, for the chain rule and substitution hint, and Appendix A, Theorem A.0.6, p. 158, for the calculus substitution rule.
- Dan Romik, [*Complex Analysis Lecture Notes*](https://danromik.com/resources/teaching/data/uploads/teaching/math205a-2020/complex-analysis-2020.pdf#page=16), 14 May 2020, §5, pp. 13–15, for the increasing bijection convention, Definition 2 and the change of variables immediately before Exercise 5.
- For substitution on one piece and summing the pieces: David R. Wilkins, Course 214, second semester 2008, §4.1, Lemma 4.1, p. 43, and p. 44 (not read; unverified).
