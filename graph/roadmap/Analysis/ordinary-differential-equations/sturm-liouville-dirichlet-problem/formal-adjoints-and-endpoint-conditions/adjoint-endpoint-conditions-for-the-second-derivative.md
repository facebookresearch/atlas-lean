# Adjoint endpoint conditions for the second derivative

For $A u=u''$ on the unit interval take $u,v\in C^2([0,1];\mathbb C)$. The adjoint endpoint conditions on $v$ are those for which $\langle v,u''\rangle=\langle v'',u\rangle$ holds for every $u$ satisfying the prescribed homogeneous endpoint conditions; the pairing is conjugate-linear in $v$. With endpoint derivatives taken from inside $[0,1]$:

- If $u(0)=u(1)=0$, the adjoint conditions are $v(0)=v(1)=0$.
- If $u(0)=u'(0)=0$, the adjoint conditions are $v(1)=v'(1)=0$; initial and final conditions are adjoint to one another, not to themselves.
- If $u$ has no endpoint restrictions, the adjoint conditions are $v(0)=v'(0)=v(1)=v'(1)=0$. Conversely, all four zero conditions on $u$ leave $v$ unrestricted.

## Depends on

- [Formal adjoint of a second-order expression on an interval](formal-adjoint-of-a-second-order-interval-expression.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Right derivative of the pressure](../../../../StatisticalMechanics/random-cluster-model/convexity-of-the-free-energy-and-edge-densities/pressure-right-deriv.md)
- [Left derivative of the pressure](../../../../StatisticalMechanics/random-cluster-model/convexity-of-the-free-energy-and-edge-densities/pressure-left-deriv.md)

## Proof depends on

- [Green boundary form for a second-order expression on an interval](green-boundary-form-for-a-second-order-interval-expression.md): for $A=D^2$ the boundary expression reduces to $[\overline v u'-\overline{v'}u]_0^1$.
- [Hermite interpolant in Lagrange form](../../../numerical-analysis/polynomial-and-spline-interpolation/eval-hermite-interpolant.md): two-node Hermite interpolation allows the unrestricted endpoint values and derivatives to vary independently, componentwise over the reals.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=8), §10.2, definition of adjoint boundary conditions after (10.7) and Example 10.10, printed pp. 251–252; endpoint notation on p. 250.
