# Whitening and the spike-triggered average for elliptical stimuli

Let $S\in\mathbb R^d$, $d\ge 1$, be a random stimulus with an elliptically
symmetric law about zero: $S=AZ$ for an invertible real matrix $A$ and a
random vector $Z$ whose law is invariant under all orthogonal transformations.
Assume $E\|S\|^2<\infty$ and that the second-moment matrix
$\Sigma=E[SS^{\mathsf T}]$ is positive definite. On the same probability space
let $Y\in\{0,1\}$ indicate a spike. For a nonzero filter $w\in\mathbb R^d$ and
a Borel function $N:\mathbb R\to[0,1]$, assume

$$
T=w\cdot S,\qquad E[Y\mid\sigma(S)]=N(T)\quad\text{almost surely},\qquad p=E[N(T)]>0.
$$

There exists an invertible real $d\times d$ matrix $W$ with
$W\Sigma W^{\mathsf T}=I_d$. For every such whitening matrix, $X=WS$ is
spherically symmetric with second-moment matrix $I_d$, and the transformed
filter $u=(W^{-1})^{\mathsf T}w$ satisfies $u\cdot X=T$.

The weighted moments $E[\|S\|N(T)]$ and $E[|T|N(T)]$ are finite. For
$E[T N(T)]\ne 0$, Paninski (2003, Theorem 1) identifies the population
spike-triggered average in the original coordinates as

$$
M=E[S\mid Y=1]=c\Sigma w,\qquad c=\frac{E[T N(T)]}{p\,w^{\mathsf T}\Sigma w}.
$$

For every such whitening matrix, $E[X\mid Y=1]=c u$. Both formulas also
hold when $E[T N(T)]=0$, in which case both averages vanish. The corrected
average $\Sigma^{-1}M$ spans the filter line exactly when $E[T N(T)]\ne 0$.

## Depends on

- [The stimulus law given a spike in a linear–nonlinear model](ln-spike-conditioned-stimulus-law.md)
- [Elliptical symmetry of a law](../consistency-of-the-spike-triggered-average/is-elliptical.md)
- [Spherical symmetry of a law](../consistency-of-the-spike-triggered-average/is-spherical.md)
- [Uncentered second-moment matrix](../consistency-of-the-spike-triggered-average/cov-matrix.md)
- [Positive definite matrix](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)

## Proof depends on

- [Filter recovery by the spike-triggered average under spherical symmetry](spherical-spike-triggered-average.md)
- [Positive-definite matrices are congruent to the identity](../../../LinearAlgebra/bilinear-and-quadratic-forms/simultaneous-diagonalization-by-congruence/exists-is-unit-transpose-mul-mul-eq-one.md)
- [Criteria for an orthogonal matrix](../../../GroupTheory/linear-groups/orthogonal-and-unitary-groups/plane-symmetry-groups/criteria-for-a-real-orthogonal-matrix.md)
- [Change of variables for expected values](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md)

## Sources

- L. Paninski, "Convergence properties of three spike-triggered analysis techniques", Network: Comput. Neural Syst. 14 (2003) 437–464, Theorem 1 (not read; unverified).
- The formulation for every whitening matrix and the zero-gain case are derived here.
