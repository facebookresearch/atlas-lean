# Solution of Airy’s equation from its data at zero

Let $U,V$ denote the two normalized power series for Airy’s equation, with constant and linear coefficients $(1,0)$ and $(0,1)$, respectively. Their initial data are

$$
(U(0),U'(0))=(1,0),\qquad (V(0),V'(0))=(0,1).
$$

For arbitrary real $a,b$, the solution of $y''=xy$ with $y(0)=a$ and $y'(0)=b$ is given near $0$ by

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

## Expansion

Attach the evaluation of the constant and linear coefficients as the value and derivative at zero in Lebl, §7.1.3–4, pp. 330–331, and Example 7.2.2, p. 338.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §7.2, Example 7.2.2, pp. 337–338, concluding general solution and initial conditions on p. 338.
