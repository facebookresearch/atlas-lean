# Compatibility of prescribed partial derivatives on a box

Let the independent variables range over a product of nonempty open intervals, with two or three factors as indicated. The table gives all real $C^2$ solutions of five systems. Here $a,b$ are real constants, and the free functions have class $C^2$ on the indicated factors.

| Equations | General solution |
| --- | --- |
| $u_{xx}=u_y=0$ in $(x,y)$ | $ax+b$ |
| $u_{xy}=u_{xz}=0$ in $(x,y,z)$ | $F(x)+G(y,z)$ |
| $u_{xy}=u_{xz}=u_{yz}=0$ in $(x,y,z)$ | $F(x)+G(y)+H(z)$ |
| $u_{xx}=6xy$, $u_y=x^3$ in $(x,y)$ | $x^3y+ax+b$ |
| $u_{xx}=6xy$, $u_y=-x^3$ in $(x,y)$ | No solution |

In particular the second row leaves a free function of two variables, not just a sum of three one-variable functions.

## Depends on

- [Partial derivative along a coordinate axis](../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md): $u_{xy}$ denotes the $y$ derivative of $u_x$; all derivatives are classical in the box.

## Proof depends on

- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-theorem.md): a zero derivative makes a function constant on each interval slice. Thus in row one $u$ depends only on $x$ and its derivative is constant. In rows two and three, $u_x$ depends only on $x$: first vary $y$ at fixed $z$, then $z$ at fixed $y$. For fixed $y_0,z_0$ take $F(x)=u(x,y_0,z_0)$. Since $(u-F)_x=0$, the difference is a function of $(y,z)$ only. If $u_{yz}=0$ as well, the $y$ derivative of that remainder is independent of $z$. Subtracting its slice at $z_0$ leaves a function of $z$ alone.
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): for either sign write $u_y=\sigma x^3$, $\sigma=\pm1$. Integration in $y$ gives $u=\sigma x^3 y+h(x)$ with $h\in C^2$. Substitution gives $h^{\prime\prime}(x)=6(1-\sigma)xy$ for every $(x,y)$ in the rectangle. For $\sigma=1$ this makes $h$ affine. For $\sigma=-1$, fix any nonzero $x$ in its interval; the right side varies with $y$ while the left side does not. Finally, differentiating each displayed family verifies all equations in its row.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=36), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems, Problem 6, printed p. 26, immediately before (1.2.16). Finding all five solution families, or showing incompatibility, is posed as an exercise in Problem 6. The argument works directly with $C^2$ slices.
