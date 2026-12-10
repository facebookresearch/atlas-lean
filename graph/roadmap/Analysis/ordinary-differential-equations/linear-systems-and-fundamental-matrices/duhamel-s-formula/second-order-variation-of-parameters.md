# Variation of parameters for a second-order linear equation

Let $p,q,g$ be real functions on an interval, and consider the equation

$$
y''+p(t)y'+q(t)y=g(t).
$$

When the leading coefficient is $a(t)$ instead of one, this form is obtained on intervals where $a$ does not vanish by dividing both sides by $a(t)$.

Suppose the homogeneous equation has linearly independent solutions $h_1,h_2$ whose constant linear combinations give its general solution. Variation of parameters replaces those constants by functions $u,v$ of $t$. Their derivatives are found from the system

$$
\begin{aligned}
h_1 u'+h_2 v' &= 0,\\
h_1' u'+h_2' v' &= g.
\end{aligned}
$$

If $u,v$ are obtained by integrating these derivatives on the interval, then $y=u h_1+v h_2$ solves the given equation there.

## Depends on

- [Scalar linear ordinary differential equation](scalar-linear-ordinary-differential-equation.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md): independence of the two homogeneous solutions over the real scalars.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the primes denote derivatives in the interval variable.

## Proof depends on

- [Product rule for the amount $V c_i$ of a species at one instant](../../../../Chemistry/amounts-and-stoichiometry/process-material-balances/species-balances-of-variable-volume-reactors/stock-deriv-eq.md): the rule applies to arbitrary differentiable real factors.

## Expansion

Attach the sum rule for derivatives of real functions used with the product rule in Lebl, §2.5.3, p. 108.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §2.5.3, pp. 108–109 (the two equations for the parameter derivatives and the normalization in the final paragraph); §2.1, Theorem 2.1.3, p. 81, for the homogeneous solution pair used as input.

## Related topics

- [General solution from one particular solution](general-solution-from-one-particular-solution.md)
- [Variation of constants for time-varying linear systems](../variation-of-parameters-time-varying.md)
