# Variation of parameters for a second-order linear equation

Let $p,q,g$ be real functions on an interval, and consider the equation

$$
y''+p(t)y'+q(t)y=g(t).
$$

When the leading coefficient is $a(t)$ instead of one, this form is obtained on intervals where $a$ does not vanish by dividing both sides by $a(t)$.

Suppose $h_1,h_2$ are linearly independent solutions of the homogeneous equation and their constant linear combinations exhaust its solutions on the interval. To construct a particular solution, seek functions $u,v$ whose derivatives satisfy the two pointwise conditions

$$
\begin{aligned}
h_1 u'+h_2 v' &= 0,\\
h_1' u'+h_2' v' &= g.
\end{aligned}
$$

Whenever these equations can be solved for the two derivatives throughout the interval and the resulting functions have antiderivatives $u,v$ there, $y=u h_1+v h_2$ is a particular solution on that interval.

## Depends on

- [Scalar linear ordinary differential equation](scalar-linear-ordinary-differential-equation.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md): independence of the two homogeneous solutions over the real scalars.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the primes denote derivatives in the interval variable.

## Proof depends on

- [Product rule for the amount $V c_i$ of a species at one instant](../../../../Chemistry/amounts-and-stoichiometry/process-material-balances/species-balances-of-variable-volume-reactors/stock-deriv-eq.md): the rule applies to arbitrary differentiable real factors.

## Expansion

Attach the sum rule for derivatives of real functions used with the product rule in Lebl, §2.5.3, p. 108.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §2.5.3, pp. 108–109 (the two equations for the parameter derivatives and the normalization in the final paragraph); §2.1, Theorem 2.1.3, p. 81, for the fact that independence implies the spanning hypothesis when $p,q$ are continuous.

## Related topics

- [Is Linear ODESolution On](../../../../Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/is-linear-odesolution-on.md): the interval-relative $C^2$ homogeneous second-order solution predicate.
- [Variation of constants for time-varying linear systems](../variation-of-parameters-time-varying.md)
