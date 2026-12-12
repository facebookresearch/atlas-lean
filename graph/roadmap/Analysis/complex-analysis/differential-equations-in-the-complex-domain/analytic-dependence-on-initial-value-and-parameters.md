# Joint analyticity in the independent variable, initial value and parameters

Suppose $f:\Omega\times\Lambda\to\mathbb C$ is analytic on its complex domain and $(a,b,\lambda_0)\in\Omega\times\Lambda$. Keep $a$ fixed. In a neighborhood of $(a,b,\lambda_0)$ the solution $W$ of

$$
\partial_z W(z,v,\lambda)=f(z,W(z,v,\lambda),\lambda),\qquad W(a,v,\lambda)=v
$$

is unique and is jointly analytic in $(z,v,\lambda)$.

The steps of the proof are in [Picard iteration in the complex domain](complex-picard-iteration/README.md). In the pinned Mathlib, `Complex.dist_le_div_mul_dist_of_mapsTo_ball` is a Schwarz-type bound for bounded holomorphic maps of a disc.

## Depends on

- [Analytic initial-value problem in the complex domain](analytic-initial-value-problem.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): complex differentiability.

## Proof depends on

- [Existence disc for a scalar analytic initial-value problem](existence-disc-for-an-analytic-initial-value-problem.md)
- [The complex Picard operator with parameters is jointly analytic](complex-picard-iteration/picard-operator-with-parameters-is-jointly-analytic.md)
- [Picard estimates uniform in the initial value and parameters](complex-picard-iteration/picard-estimates-uniform-in-initial-value-and-parameters.md)
- [Weierstrass convergence theorem in several variables](../several-complex-variables/locally-uniform-limits-of-holomorphic-functions/differentiable-on-of-tendsto-locally-uni.md)
- [Hartogs' theorem on separate analyticity on an open set](../several-complex-variables/hartogs-theorem-on-separate-analyticity/separate-analyticity-on-an-open-set.md): a function analytic in each variable is complex differentiable in all of them.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS Graduate Studies in Mathematics 140, author-hosted version, §4.1, Theorem 4.2, p. 113, (4.10).
