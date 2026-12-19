# Lagrange-multiplier form of holonomically constrained motion is well posed

Let $M:\mathbb R^n\to\mathbb R^{n\times n}$ and $F:\mathbb R^n\times\mathbb R^n\times\mathbb R\to\mathbb R^n$ be $C^1$, with $M(q)$ symmetric positive definite for every $q$. Let $g:\mathbb R^n\to\mathbb R^m$ be $C^3$ and suppose its Jacobian $G(q)=Dg(q)$ has rank $m$ on $\mathcal M=g^{-1}(0)$.

Fix $t_0\in\mathbb R$ and consistent data $q_0\in\mathcal M$, $v_0\in\ker G(q_0)$. There is a unique local solution on an open time interval containing $t_0$, with $q$ of class $C^2$ and $\lambda$ continuous with values in $\mathbb R^m$, of

$$
\begin{aligned}
M(q)\ddot q &= F(q,\dot q,t)+G(q)^{\mathsf T}\lambda, & g(q)&=0,\\
q(t_0)&=q_0, & \dot q(t_0)&=v_0.
\end{aligned}
$$

Uniqueness means that any two solutions agree near $t_0$. At $(q,v,t)$ near $(q_0,v_0,t_0)$, force balance and the acceleration constraint determine the multiplier $\Lambda(q,v,t)$ uniquely. This function is locally Lipschitz in $(q,v,t)$. The second-order ODE with $\lambda(t)=\Lambda(q(t),\dot q(t),t)$ substituted preserves both $g(q)=0$ and $G(q)\dot q=0$.

In any local $C^3$ chart of $\mathcal M$ about $q_0$ with inverse $\Phi:U\to\mathcal M$, $U\subseteq\mathbb R^{n-m}$ open, the same motion is given by $q(t)=\Phi(u(t))$. The reduced second-order equation of virtual work (Lagrange–d'Alembert) is

$$
D\Phi(u)^{\mathsf T}\bigl(M(q)\ddot q-F(q,\dot q,t)\bigr)=0,
\qquad q=\Phi(u).
$$

While the motion lies in the chart, the solutions of this equation with the prescribed position and velocity correspond exactly to the solutions of the multiplier system.

## Depends on

- [Position, velocity and acceleration constraints](holonomic-constraint-levels.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Jacobian matrix](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Rank of a matrix](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)
- [Positive definite matrix](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Charts on a regular level set](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/regular-level-sets/charted-space.md)

## Proof depends on

- [Acceleration and multiplier at a regular configuration](acceleration-and-multiplier.md)
- [Regularity of operator inversion at an isomorphism](../../../calculus-in-normed-spaces/smooth-maps/regularity-of-operator-inversion.md)
- [Implicit function theorem](../../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- [Local Lipschitz continuity of a continuously differentiable map on an open set](../../dependence-on-initial-data/locally-lipschitz-on-of-is-open.md)
- [Picard–Lindelöf theorem](../../existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md)
- [Propagation of the position and velocity constraints](propagation-of-holonomic-constraints.md)
- [Virtual work in a constraint chart](virtual-work-in-a-constraint-chart.md)

## Sources

- M. Arnold, [*DAE aspects of multibody system dynamics*](https://www2.mathematik.uni-halle.de/reports/sources/2016/01-2016.pdf), in *Surveys in Differential-Algebraic Equations IV*, Springer, 2017. Numbering follows the author's Halle Report 01 (2016), §2.2, pp. 9–12, (11)–(14), (16)–(20), Lemma 1 and Theorem 1 with its proof (local solvability and preservation of the constraints). Here the mass and constraints have no explicit time dependence and the multiplier has the opposite sign.
- L. R. Petzold and F. A. Potra, [*ODAE methods for the numerical solution of Euler-Lagrange equations*](https://cse.cs.ucsb.edu/sites/cse.cs.ucsb.edu/files/publications/ANM101992.pdf), Applied Numerical Mathematics 10 (1992), §2, pp. 399–400, (2.1)–(2.3), (2.5)–(2.7) and the following paragraph, and §3, p. 401, (3.4)–(3.5), for the ODE and the multiplier equation, with opposite multiplier sign.
- A. L. Dontchev and R. T. Rockafellar, [*Implicit Functions and Solution Mappings: A View From Variational Analysis*](https://sites.math.washington.edu/~rtr/papers/rtr234-Implicit2.pdf), 2nd ed., Springer, 2014, Theorem 1B.1, p. 20, and Theorem 1E.13, pp. 47–48, for the general regularity results for parameter-dependent equations, not the mechanical model.
- S. Leyendecker, S. Ober-Blöbaum, J. E. Marsden and M. Ortiz, [*Discrete mechanics and optimal control for constrained systems*](https://authors.library.caltech.edu/records/w035t-37v48/files/LeObMaOr2009.pdf), Optimal Control Applications and Methods, online edition (2009), §2, PDF pp. 3–4, (2)–(4) for the continuous forced Lagrange–d'Alembert formulation and reduction in local coordinates.
- S. Leyendecker, [*Mechanical integrators for constrained dynamical systems in flexible multibody dynamics*](https://www.ltd.tf.fau.de/files/2020/06/diss_sl.pdf), doctoral dissertation, Technische Universität Kaiserslautern, 2006, §§2.3.4–2.3.5, pp. 27–29, (2.3.18)–(2.3.20), (2.3.22) and Remark 2.3.10 for the tangent and normal spaces and the chart Jacobian.

- D. T. Greenwood, *Principles of Dynamics*, 2nd edition, Prentice-Hall, 1988, for Lagrange multipliers and holonomic constraints.
- E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and Differential-Algebraic Problems*, 2nd edition, Springer, 1996, for index reduction of constrained mechanical systems.
