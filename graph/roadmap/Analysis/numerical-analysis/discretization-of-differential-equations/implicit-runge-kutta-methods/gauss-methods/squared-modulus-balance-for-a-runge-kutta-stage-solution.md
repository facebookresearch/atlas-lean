# Squared-modulus balance for a Runge–Kutta stage solution

Let $(A,b,c)$ be a real $s$-stage Runge–Kutta tableau and put $M_{ij}=b_i a_{ij}+b_j a_{ji}-b_i b_j$. Given $z,y_0\in\mathbb C$, suppose $g\in\mathbb C^s$ satisfies the stage equations for the scalar test problem, and form the corresponding step:

$$g_i=y_0+z\sum_{j=1}^s a_{ij}g_j,\qquad y_1=y_0+z\sum_{i=1}^s b_i g_i.$$

Writing $g=x+\mathrm i y$ with $x,y\in\mathbb R^s$, one has

$$|y_1|^2-|y_0|^2
=2\operatorname{Re}(z)\sum_{i=1}^s b_i|g_i|^2
-|z|^2\bigl(x^{\mathsf T}Mx+y^{\mathsf T}My\bigr).$$

This holds for each solution, including when $I-zA$ is singular. It requires no sign condition on the weights or on $M$.

## Depends on

- [Runge–Kutta method with a general Butcher tableau](../runge-kutta-method.md): use the real plane for the complex scalar state.
- [Squared norm of a complex number](../../../../complex-analysis/several-complex-variables/pseudoconvex-domains/squared-norm-of-a-complex-number.md)

## Proof depends on

- [Runge–Kutta methods preserving quadratic invariants](../../geometric-numerical-integration/runge-kutta-methods-preserving-quadratic-invariants.md): use the expansion of a quadratic change before cancellation, not the conservation conclusion. Here neither the coefficient identity nor invariance of the squared modulus is assumed.

## Expansion

Expand the squared modulus of the step. In the cross term with index $i$, eliminate $y_0$ using stage $i$. Pair the two orders of each index pair and separate real and imaginary parts. In particular this calculation must apply to $y_0=0$ without invoking any inverse.

## Sources

Derived here by expanding the stage equations.
