# Propagation of the position and velocity constraints

Let $g:\mathbb R^n\to\mathbb R^m$ be $C^2$, with $G=Dg$. Let $q:I\to\mathbb R^n$ be a $C^2$ path on an open time interval $I$ containing $t_0$. Assume that $(q(t_0),\dot q(t_0))$ is a consistent position–velocity pair.

The position constraint $g(q(t))=0$ holds throughout $I$ if and only if the acceleration constraint

$$
G(q(t))\ddot q(t)+D^2g(q(t))[\dot q(t),\dot q(t)]=0
$$

holds throughout $I$. In either case $G(q(t))\dot q(t)=0$ for every $t\in I$.

## Depends on

- [Position, velocity and acceleration constraints](holonomic-constraint-levels.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Jacobian matrix](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)

## Proof depends on

- [Fréchet derivative of a composition](../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)
- [Mean-value bound for a continuously differentiable Banach-valued path](../../../calculus-in-normed-spaces/frechet-derivatives/directional-derivatives-on-banach-spaces/mean-value-bound-for-a-continuously-differentiable-path.md)

## Sources

- M. Arnold, [*DAE aspects of multibody system dynamics*](https://www2.mathematik.uni-halle.de/reports/sources/2016/01-2016.pdf), in *Surveys in Differential-Algebraic Equations IV*, Springer, 2017. Numbering follows the author's Halle Report 01 (2016), §2.2, pp. 8–9, (8)–(14) for the differentiated constraints, and pp. 11–12, (19) and the constraint residual argument in the proof of Theorem 1, for propagation from consistent data.
- L. R. Petzold and F. A. Potra, [*ODAE methods for the numerical solution of Euler-Lagrange equations*](https://cse.cs.ucsb.edu/sites/cse.cs.ucsb.edu/files/publications/ANM101992.pdf), Applied Numerical Mathematics 10 (1992), §2, pp. 399–400, (2.1b)–(2.3) and the paragraph after (2.7), for the two directions in the equations of motion.
