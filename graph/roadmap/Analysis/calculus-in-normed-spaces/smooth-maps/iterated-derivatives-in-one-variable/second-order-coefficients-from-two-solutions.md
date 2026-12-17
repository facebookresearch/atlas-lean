# Second-order coefficients from two independent solutions

Suppose $u,v\in C^2(I;\mathbb R)$ are linearly independent solutions of $y''+q_1 y'+q_0y=0$ on an open interval $I$ with continuous real coefficients. Let $W=u v'-u' v$. For every $t\in I$,

$$
q_1(t)=-\frac{W'(t)}{W(t)},\qquad
q_0(t)=\frac{u'(t)v''(t)-u''(t)v'(t)}{W(t)}.
$$

## Depends on

- [Wronskian](wronskian.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Continuous differentiability on a set](../continuous-differentiability-on-a-set.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Fréchet derivative at a point](../../frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Recovering a differential expression from an augmented Wronskian](augmented-wronskian-recovers-the-differential-expression.md)

## Expansion

Attach the three-column expansion (3.112), whose middle coefficient is minus the derivative of the two-function Wronskian, §3.5, p. 88.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=99), AMS Graduate Studies in Mathematics 140, §3.5, p. 88, second-order example (3.112)–(3.113), following (3.111).
