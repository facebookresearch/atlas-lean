# Reciprocal amplitude on dilating transport characteristics

Consider the real semilinear transport equation $u_t+x u_x=-u^2$. On a characteristic $x=s e^t$, wherever a classical solution is nonzero its reciprocal satisfies

$$\frac{1}{u(se^t,t)}=t+F(s),$$

with an integration constant for each characteristic segment. Equivalently the local nonzero profiles are $u(x,t)=1/(t+F(xe^{-t}))$, with $F$ continuously differentiable and the denominator nonzero on the region considered. For constant initial data $u(x,0)=-1$ the solution is $u(x,t)=1/(t-1)$ on the time interval through zero, $t<1$. Its value diverges to $-\infty$ as $t\uparrow1$. The reciprocal representation concerns nonzero branches; it does not rule out the zero solution.

## Depends on

- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): use a continuously differentiable scalar solution in the two variables.

## Proof depends on

- [The exponential path solves the linear growth equation](exponential-growth-path/exp-growth-path-has-deriv-at.md): with growth rate one the spatial curve has velocity $x$ and initial label $s=xe^{-t}$.
- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): along this curve the amplitude has derivative $u_t+xu_x=-u^2$. The derivative of its reciprocal is one on any interval on which the amplitude is nonzero.
- [Zero derivative within a closed interval gives a constant function](../linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): the reciprocal minus $t$ is constant on each such characteristic segment. The initial value $-1$ fixes that constant as $-1$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=41), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.1.5, Example 2.1.6, p. 31, following the semilinear characteristic reduction on p. 30. The nonzero qualification is needed for the reciprocal substitution in the printed solution.
