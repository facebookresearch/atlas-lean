# Three nonlinear mixed-derivative equations in characteristic coordinates

On an open rectangle $I\times J$ in the real $(x,y)$ plane, the real $C^2$ solutions of each of the following equations have the indicated form. In each row $F\in C^2(I)$ and $G\in C^2(J)$ are arbitrary real functions subject only to the restriction given there. Conversely, every function of the indicated form, with $F$, $G$ and the restriction as given, is a $C^2$ solution.

| Equation | General solution | Restriction |
| --- | --- | --- |
| $u_{xy}=u_xu_y/u$ | $u=\varepsilon\exp(F(x)+G(y))$ | $u$ is nowhere zero; $\varepsilon\in\{-1,1\}$ is constant. |
| $u_{xy}=u_xu_y$ | $u=-\log(F(x)+G(y))$ | $F(x)+G(y)>0$ throughout the rectangle. |
| $u_{xy}=u\,u_xu_y/(1+u^2)$ | $u=\sinh(F(x)+G(y))$ | No restriction on the sum. |

These are three separate equations. None of the solutions is required to have nonzero first partial derivatives.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): all derivatives are classical on the open rectangle.

## Proof depends on

- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): write the equation as $u_{xy}=a(u)u_xu_y$. Set $w=H(u)$ with $H(s)=\log|s|$, $e^{-s}$ or $\operatorname{arsinh}s=\log(s+\sqrt{1+s^2})$, respectively. The first chain rule gives $w_x=H^\prime(u)u_x$.
- [Product rule for partial derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): differentiation in $y$ gives $w_{xy}=H^{\prime\prime}(u)u_xu_y+H^\prime(u)u_{xy}$. Each substitution has $H^\prime\ne0$ and $-H^{\prime\prime}/H^\prime$ equal to $1/s$, $1$, or $s/(1+s^2)$, respectively. Thus the original equation is equivalent to $w_{xy}=0$, without dividing by $u_x$ or $u_y$.
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): fix $(x_0,y_0)$ in the rectangle. Integrating $w_{xy}=0$ along the $y$ interval shows $w_x(x,y)=w_x(x,y_0)$. Integrating in $x$ gives $w(x,y)=w(x,y_0)+w(x_0,y)-w(x_0,y_0)$, hence $w=F(x)+G(y)$. Conversely each such sum has zero mixed derivative. Inverting $H$ gives the three rows; a nowhere-zero continuous real $u$ has constant sign on the rectangle.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=69), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.4, Problems to Section 2.4, Problem 3, printed p. 59. Finding the general solutions of the three displayed equations is posed as an exercise in Problem 3; the substitutions and their restrictions are verified above. The characteristic-coordinate solution of $w_{xy}=0$ is (2.4.3)–(2.4.4), p. 54.
