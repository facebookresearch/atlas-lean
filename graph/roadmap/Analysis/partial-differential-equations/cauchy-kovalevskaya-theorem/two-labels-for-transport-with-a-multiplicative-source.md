# Two spatial labels for transport with a multiplicative source

Consider the equation $u_t+2t\,u_x+x\,u_y=12xtu$ for a real $C^1$ function on $(x,y,t)\in\mathbb R^3$. Its solutions are exactly

$$u(x,y,t)=\exp(6xt^2-3t^4)\,F\!\left(x-t^2,\,y-xt+\tfrac23t^3\right),\qquad F\in C^1(\mathbb R^2;\mathbb R).$$

The two arguments of $F$ are the initial spatial coordinates of the characteristic through $(x,y,t)$. In particular, $F(x,y)=u(x,y,0)$.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): both the classical solution and its profile on the initial plane are continuously differentiable.

## Proof depends on

- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): for a characteristic having initial labels $(c,d)$, evaluate $u$ along $(t^2+c,\,ct+t^3/3+d,\,t)$. Its derivative there is the transport derivative in the equation.
- [Uniqueness for scalar linear equations through an integrating factor](../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-on-icc-of-has-deriv-within-at-linear.md): the amplitude along each curve satisfies a homogeneous scalar linear equation. An integrating factor accounts also for profiles that vanish or change sign; division by $u$ is not needed.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=51), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.2.1, Example 2.2.2, p. 41, especially the last displayed formula. The same equation is repeated with a conflicting expression in Example 2.2.3 on p. 42; the formula here is the final expression of Example 2.2.2.
