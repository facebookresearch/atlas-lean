# Three nonlinear mixed-derivative equations in characteristic coordinates

On an open rectangle $I\times J$ in the real $(x,y)$ plane, the real $C^2$ solutions of each of the following equations have the indicated form. In each row $F\in C^2(I)$ and $G\in C^2(J)$ are arbitrary real functions subject only to the restriction given there. Conversely, every function of the indicated form, with $F$, $G$ and the restriction as given, is a $C^2$ solution.

| Equation | General solution | Restriction |
| --- | --- | --- |
| $u_{xy}=u_xu_y/u$ | $u=\varepsilon\exp(F(x)+G(y))$ | $u$ is nowhere zero; $\varepsilon\in\{-1,1\}$ is constant. |
| $u_{xy}=u_xu_y$ | $u=-\log(F(x)+G(y))$ | $F(x)+G(y)>0$ throughout the rectangle. |
| $u_{xy}=u\,u_xu_y/(1+u^2)$ | $u=\sinh(F(x)+G(y))$ | No restriction on the sum. |

These are three separate equations. None of the solutions is required to have nonzero first partial derivatives.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [Product rule for partial derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

A good expansion links:

- a page for the functions with zero mixed derivative: $w\in C^2(I\times J)$ satisfies $w_{xy}=0$ if and only if $w=F(x)+G(y)$ with $F\in C^2(I)$, $G\in C^2(J)$;
- a page for the substitution identity $(H\circ u)_{xy}=H''(u)\,u_xu_y+H'(u)\,u_{xy}$ for $u\in C^2$ and $H\in C^2$;
- a page for the symmetry of the second partial derivatives of a $C^2$ function of two variables (Schwarz's theorem);
- a page for the inverse hyperbolic sine and its derivative $(1+s^2)^{-1/2}$;
- the [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md) and the [Intermediate value theorem](../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=69), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.4, Problems to Section 2.4, Problem 3, printed p. 59, for the three equations treated here. The main result is derived here.
