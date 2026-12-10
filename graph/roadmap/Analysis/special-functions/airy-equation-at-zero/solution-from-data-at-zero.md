# Solution of Airy’s equation from its data at zero

Let $U,V$ denote the two normalized power series for Airy’s equation, with constant and linear coefficients $(1,0)$ and $(0,1)$, respectively. Their initial data are

$$
(U(0),U'(0))=(1,0),\qquad (V(0),V'(0))=(0,1).
$$

For arbitrary real $a,b$, the solution of $y''=xy$ with $y(0)=a$ and $y'(0)=b$ is

$$
y(x)=aU(x)+bV(x).
$$

As $a,b$ vary, these combinations give the general solution.

## Depends on

- [Airy’s ordinary differential equation](airy-equation.md)
- [Normalized power series for Airy’s equation](normalized-series.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the derivative at zero is the second initial datum.

## Proof depends on

- [Coefficient recurrence for Airy’s equation at zero](coefficient-recurrence.md): iterating the two free coefficients gives the two normalized series.
- [Global existence and uniqueness for homogeneous linear ODEs](../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): uniqueness for prescribed $(y(0),y'(0))$, in first-order system form.

## Expansion

Attach convergence of the two displayed series and the evaluation of their first derivatives at zero used in Lebl, §7.2, Example 7.2.2, pp. 337–338.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §7.2, Example 7.2.2, pp. 337–338, concluding general solution and initial conditions on p. 338.
