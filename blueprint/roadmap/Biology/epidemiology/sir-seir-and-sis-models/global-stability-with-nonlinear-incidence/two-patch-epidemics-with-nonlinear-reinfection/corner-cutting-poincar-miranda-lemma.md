# Corner-cutting Poincaré–Miranda lemma

This page concerns a two-dimensional variant of the Poincaré–Miranda theorem for a continuous map of the unit square that vanishes at one corner. It asks when such a map still has a zero strictly inside the square, away from that corner.

Let $F=(F_1,F_2):[0,1]^2\to\mathbb R^2$ be a map of the closed unit square with components $F_1$ and $F_2$, written $F(x,y)=(F_1(x,y),F_2(x,y))$. Here $\partial F_1/\partial y$ is the partial derivative of $F_1$ with respect to the second coordinate $y$, and $\partial F_2/\partial x$ is the partial derivative of $F_2$ with respect to the first coordinate $x$. The set $(0,1)^2$ is the open unit square, and a zero of $F$ is a point $(x_0,y_0)$ with $F(x_0,y_0)=(0,0)$.

**Lemma.** Let $F=(F_1,F_2):[0,1]^2\to\mathbb R^2$ be continuous with $F(0,0)=0$, $F_1(x,0)>0$ for $x\in(0,1]$, $F_1(x,1)<0$ for $x\in[0,1]$, $F_2(0,y)>0$ for $y\in(0,1]$, $F_2(1,y)<0$ for $y\in[0,1]$, and suppose $\partial F_1/\partial y$, $\partial F_2/\partial x$ are right-continuous at the origin with positive values there. Then $F$ has a zero in $(0,1)^2$.

## Expansion

The lemma, after shrinking the box away from the origin, applies the classical Poincaré–Miranda theorem (the $n$-dimensional Bolzano theorem) and yields a zero in $(0,1)^2$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. G. Calvo, A. Hernández, M. A. Porter and F. Sanchez, *A two-patch epidemic model with nonlinear reinfection*, arXiv:1907.08887 (2019), Proposition 3.6. <https://doi.org/10.48550/arXiv.1907.08887>
