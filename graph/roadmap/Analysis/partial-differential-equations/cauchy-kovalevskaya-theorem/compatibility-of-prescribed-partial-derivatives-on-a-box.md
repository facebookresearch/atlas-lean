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

- [Partial derivative along a coordinate axis](../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-theorem.md)
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=36), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 1, Problem 6, printed p. 26, immediately before (1.2.16), for the five systems treated here. The main result is derived here.
