# Implicit substrate law behind the inlet front

Let $s$ solve the outer substrate equation in $0<y<t$. Take a point $(y,t)$ there with $f(t-y)>0$. Suppose $s$ is positive along the segment from $(0,t-y)$ to $(y,t)$, continuous up to its inlet value and differentiable in the open region. Then

$$
K_s\log\!\left(\frac{s(y,t)}{f(t-y)}\right)+s(y,t)-f(t-y)=-\mu y.
$$

The logarithm is natural. This is a formula for the reduced solution, not for the unreduced concentrations.

## Depends on

- [Outer quasi-steady transport law for the substrate](outer-quasi-steady-transport-law.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Partial derivative as a Fréchet derivative](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv-eq-fderiv-apply.md)
- [Directional derivative from the gradient](../../../Analysis/real-functions/multivariable-calculus/gradient/has-deriv-at-line-of-has-fderiv-at.md): restrict to the line of constant $t-y$.
- [Derivative of the logarithm of absolute value on each half-line](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/invariant-regions/planar-first-integrals-by-integrating-factors/derivative-of-log-abs-on-half-lines.md): use the positive half-line.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): apply the real chain rule to the logarithm of the ratio.
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): use the constant derivative along the segment.

## Sources

- A. C. Fowler, [*Convective Diffusion of an Enzyme Reaction*](https://people.maths.ox.ac.uk/fowler/papers/1977.1.pdf#page=4), *SIAM Journal on Applied Mathematics* 33 (1977), no. 2, 289–297, §3, p. 292, (25)–(26).
