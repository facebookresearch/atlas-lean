# Where wave data on a parabolic arc determine the solution

Consider all real $C^2$ solutions of $u_{tt}=u_{xx}$ on the plane that satisfy the following data, with the first coordinate denoting position and $u_t$ the partial derivative in the second (time) coordinate:

$$
u(s,s^2/2)=s^3,\qquad u_t(s,s^2/2)=2s\qquad (-1\le s\le1).
$$

They agree exactly on the closed parallelogram

$$
-\tfrac12\le x+t\le\tfrac32,\qquad -\tfrac32\le x-t\le\tfrac12.
$$

There the common value is $u(x,t)=2xt$. This polynomial is a solution on the whole plane, but at **each** point outside the parallelogram another global smooth solution with the same data takes a different value.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [D'Alembert's formula for the wave equation on the line](d-alembert-s-formula.md)
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Expansion

A good expansion links:

- the two-profile form: every real $C^2$ solution of $u_{tt}=u_{xx}$ on the plane is $F(x+t)+G(x-t)$ with $F,G\in C^2(\mathbb R)$ (Ivrii, (2.3.7), p. 46);
- the slopes of the two profiles forced by the data: $F'(\alpha)=\alpha$ on $[-\tfrac12,\tfrac32]$ and $G'(\beta)=-\beta$ on $[-\tfrac32,\tfrac12]$;
- a smooth bump function on $\mathbb R$, nonzero at a given point and zero outside a given neighbourhood of it.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=61), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). §2.3, Problem 8, (2.3.14)–(2.3.16), printed p. 51, for the setting: the wave equation with displacement and velocity data on the parabolic arc. §2.3, (2.3.7), printed p. 46, for the general solution written in the characteristic variables $x+t$ and $x-t$, an ingredient of the derivation. The main result is derived here.
