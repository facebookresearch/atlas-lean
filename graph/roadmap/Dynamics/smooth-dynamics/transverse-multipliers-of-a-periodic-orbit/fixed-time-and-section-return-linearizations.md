# Fixed-time and section-return linearizations

Let $f$ be a $C^k$ autonomous vector field on an open subset of $\mathbb R^n$, with $k\ge1$ and $n\ge2$, and let $\Phi(t,x)$ denote its local flow. Fix a nonconstant periodic solution through $x_0$, with least positive period $T$: $\Phi(t+T,x_0)=\Phi(t,x_0)$ for every $t$. Take a local section $\Sigma=\{S=0\}$ through $x_0$, with $S$ of class $C^k$ and $DS(x_0)f(x_0)\ne0$. Its tangent hyperplane is $E=\ker DS(x_0)$.

There are two different derivatives at $x_0$:

- $M=D_x\Phi(T,x_0)$, the monodromy operator, differentiates the flow at a **fixed** elapsed time on the whole state space.
- $A=D(P_\Sigma)_{x_0}:E\to E$ differentiates the local return map **on the section**. Here $P_\Sigma(y)=\Phi(\tau(y),y)$ and $\tau(y)$ is the local branch of return time near $T$, with $\tau(x_0)=T$ and $S(\Phi(\tau(y),y))=0$.

Here $M$ is the monodromy matrix for $\dot y=Df(\Phi(t,x_0))y$ (Teschl, Lemma 12.1, p. 316), so its eigenvalues on complexification are the Floquet multipliers; the eigenvalues of $A$ on complexification are the transverse multipliers.

## Depends on

- [Monodromy matrix, Floquet multipliers and Floquet exponents](../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)
- [Return time to a transversal hypersurface](../period-functions-and-limit-cycles-of-planar-syst/melnikov-integrals-for-periodic-orbits/return-time-to-a-transversal-hypersurface.md)
- [Maximal MFlow](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md)
- [Real $n$-space with the Euclidean norm](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=328), AMS Graduate Studies in Mathematics 140, author’s preliminary version, §6.4, p. 197, (6.23)–(6.25); §12.1, pp. 315–316, (12.2)–(12.8); §12.2, p. 317, (12.9) and the operators compared in Theorem 12.4; §3.6, p. 93, name for the monodromy eigenvalues.
