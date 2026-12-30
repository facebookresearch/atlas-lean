# Radial and tangent variations of a unit-circle solution

Consider the real planar system

$$
u'=-v+u(1-u^2-v^2),\qquad v'=u+v(1-u^2-v^2).
$$

Along its periodic solution $\gamma(t)=(\cos t,\sin t)$, the solution operator of the first variational equation from time $0$ to $t$ is

$$
\begin{pmatrix}e^{-2t}\cos t&-\sin t\\ e^{-2t}\sin t&\cos t\end{pmatrix}.
$$

In particular after time $2\pi$ it is diagonal in the initial radial and tangent directions, with entries $e^{-4\pi}$ and $1$, respectively.

## Depends on

- [First variational equation along a periodic solution](first-variation-along-a-periodic-solution.md)
- [Linear Solution Operator](../../../dependence-on-initial-data/linear-solution-operator.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Transport of the velocity along a periodic orbit](transport-of-the-orbit-velocity.md)
- [Fundamental matrix of a linear system](../../../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): when the matrix is the identity at time zero, its columns are the unique solutions starting at the standard basis vectors.

## Expansion

- Prove that $y(t) = (e^{-2t}\cos t, e^{-2t}\sin t)$ solves the first variational equation along $\gamma$ with $y(0) = (1, 0)$ (stated without proof in Teschl, 2012, §12.2, example after Theorem 12.4).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=329), AMS Graduate Studies in Mathematics 140, §12.2, p. 318, example between Theorem 12.4 and Corollary 12.5, with the velocity identity (12.6) on p. 316.
- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=92), author's preliminary version of AMS Graduate Studies in Mathematics 140 (2012), §3.4, p. 81, Theorem 3.9 and (3.80)–(3.82), for uniqueness and the columns of the principal matrix solution.
