# Position, velocity and acceleration constraints

Let $g:\mathbb R^n\to\mathbb R^m$ be $C^2$, with Jacobian $G(q)=Dg(q)$. The constraint has no explicit time dependence. For a position $q$, velocity $v$ and acceleration $a$ in $\mathbb R^n$, the three levels of the constraint are

$$
\begin{aligned}
\text{position:}\quad & g(q)=0,\\
\text{velocity:}\quad & G(q)v=0,\\
\text{acceleration:}\quad & G(q)a+D^2g(q)[v,v]=0.
\end{aligned}
$$

Here $D^2g(q)[v,v]$ is the vector obtained by evaluating the second derivative of each component of $g$ on the pair $(v,v)$. A position–velocity pair $(q,v)$ is consistent if it satisfies the first two conditions.

## Depends on

- [Euclidean space](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Jacobian matrix](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

None. These are definitions.

## Sources

- L. R. Petzold and F. A. Potra, [*ODAE methods for the numerical solution of Euler-Lagrange equations*](https://cse.cs.ucsb.edu/sites/cse.cs.ucsb.edu/files/publications/ANM101992.pdf), Applied Numerical Mathematics 10 (1992), §2, p. 399, (2.1b)–(2.3), and p. 400, paragraph after (2.7) on initial position and velocity. Here the constraints are independent of time.
- M. Arnold, [*DAE aspects of multibody system dynamics*](https://www2.mathematik.uni-halle.de/reports/sources/2016/01-2016.pdf), in *Surveys in Differential-Algebraic Equations IV*, Springer, 2017. Numbering follows the [author's preliminary version](https://sim.mathematik.uni-halle.de/arnold/publications_full.html), Halle Report 01 (2016), §2.2, pp. 8–9, (8)–(14), and p. 11, (19).
