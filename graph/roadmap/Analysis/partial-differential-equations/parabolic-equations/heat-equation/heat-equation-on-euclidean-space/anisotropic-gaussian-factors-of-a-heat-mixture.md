# Gaussian convolution factors of a finite Gaussian mixture

Let the probability measure on $\mathbb R^d$ be a finite positive mixture

$$\mu=\sum_{j=1}^m p_j N(b_j,C_j),\qquad p_j>0,\quad\sum_jp_j=1.$$

The centers are arbitrary. Each covariance $C_j$ is a real symmetric positive semidefinite matrix, and $N(b,C)$ is the Gaussian probability measure with mean $b$ and covariance $C$, the law of $b+C^{1/2}Z$ for a standard Gaussian vector $Z$; a Gaussian is allowed to live on an affine subspace or at one point. A **removable covariance** is a real symmetric $S\succeq0$ such that $\mu=N(0,S)*\nu$ for some probability measure $\nu$, not assumed to be a mixture. The order $A\preceq B$ means that $B-A$ is positive semidefinite.

Exactly the common positive semidefinite lower bounds of the $C_j$ are removable. For each such $S$ the unique probability measure $\nu$ with $\mu=N(0,S)*\nu$ is

$$\nu=\sum_j p_jN(b_j,C_j-S).$$

## Depends on

- [Char Fun eq of is Gaussian](../../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/char-fun-eq-of-is-gaussian.md)
- [Convolution of probability measures](../../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/conv.md)

## Proof depends on

- [Sums of independent multivariate Gaussian vectors](../../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/map-sum-multivariate-gaussian-of-i-indep.md)
- [Characteristic function of a measure](../../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Characteristic function of a sum of independent random vectors](../../../../../Probability/characteristic-functions/independence-and-characteristic-functions/char-fun-map-add-eq-mul.md)
- [Characteristic functions determine finite measures](../../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/inversion-formula/char-fun-determines-finite-measures.md)
- [At arbitrarily large times, finitely many phases $e^{i\omega_jt}$ are simultaneously close to $1$](../../../../../NumberTheory/diophantine-approximation/recurrence-of-finitely-many-phases.md): for the directional lower bound on the characteristic function of $\nu$.
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): characteristic functions of probability measures have modulus at most $1$.
- [Char Fun eq of is Gaussian](../../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/char-fun-eq-of-is-gaussian.md): the Gaussian characteristic function $\exp(i\langle b,\xi\rangle-\xi^{\mathsf T}C\xi/2)$, which never vanishes.

## Expansion

- Formalize the identification of the removable covariances of a finite Gaussian mixture.

## Sources

The main result is derived here.
