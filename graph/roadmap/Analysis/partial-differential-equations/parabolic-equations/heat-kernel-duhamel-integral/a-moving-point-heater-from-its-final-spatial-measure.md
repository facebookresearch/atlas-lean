# A moving point heater from its final spatial measure

On $\mathbb R^d$, $d\ge1$, let heat diffuse with unknown constant real symmetric positive definite tensor $D$ (the generator is $\sum D_{ij}\partial_i\partial_j$). At the known observation time $T>0$ the heater's position is $c$. At age $s\in[0,T]$, meaning time $T-s$, its position was $c-sv$ for an unknown constant velocity $v$. A finite nonnegative measure $\mu$ on ages specifies the injected heat, with no other input or initial heat. The datum is the whole final spatial measure $Y$ in fixed spatial coordinates, not a list of point temperatures. An age-zero impulse is allowed. Write $N(z,V)$ for the Gaussian probability with mean $z$ and covariance $V$, including $N(z,0)=\delta_z$. The model is

$$Y=\int_{[0,T]}N(c-sv,2sD)\,d\mu(s).$$

For a nonzero **non-Gaussian** realizable snapshot, put $M=Y(\mathbb R^d)$, let $S$ be the supremum of the support of $\mu$ and let $\rho$ be the law of $s/S$ under $\mu/M$. Then $S>0$, and the data determine exactly

$$ M,\qquad c,\qquad w=Sv,\qquad B=SD,\qquad \rho.$$

Here and below Gaussian or Dirac refers to the law after dividing by $M$. The full set of compatible parameters is obtained by choosing **any** $0<S\le T$, setting $D=B/S$, $v=w/S$, and pushing $M\rho$ forward by $u\mapsto Su$ for the age history. The support of $\rho$ reaches one but need not have an atom there. Thus, for example, knowing the oldest age removes the one scale ambiguity. The source endpoint $c$ is identified even if no injection occurred there.

**Exceptional snapshots.** For a nondegenerate Gaussian snapshot of mean $m$ and covariance $V$, the realizations are exactly, for arbitrary $S\in(0,T]$ and $v\in\mathbb R^d$, $D=V/(2S)$, $c=m+Sv$, $\mu=M\delta_S$. A singular Gaussian snapshot other than a point mass is not realizable. For a Dirac snapshot $M\delta_z$ the realizations are exactly $\mu=M\delta_0$, $c=z$, with arbitrary $D>0$ and $v$. For $Y=0$, $\mu=0$ and all source and medium parameters are arbitrary. Signed histories and drift of the medium are not admitted.

## Depends on

- [Heat Duhamel](heat-duhamel.md)
- [Mathlib's multivariate Gaussian](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/eq-multivariate-gaussian-of-char-fun-eq.md)
- [A probability measure composed with a Markov kernel](../../../../MeasureTheory/optimal-transport/wasserstein-distances/bind.md)

## Proof depends on

- [Fundamental solution of the heat equation](../heat-equation/heat-kernel.md)
- [Hausdorff moment determinacy on \[0, 1\]](../../../harmonic-analysis/integral-transforms/moment-problem-for-compactly-supported-measures/measure-eq-of-forall-integral-pow-eq.md)

## Expansion

A good expansion links:

- The fundamental solution of $\partial_t u=\sum D_{ij}\partial_i\partial_j u$ on $\mathbb R^d$ for a constant real symmetric positive definite $D$: at time $s>0$ it is the density of $N(0,2sD)$.
- The exponential moments of a Gaussian law in a direction: $\int e^{z\,\eta\cdot x}\,dN(a,\Sigma)(x)=\exp(z\,\eta\cdot a+\tfrac12z^2\,\eta^T\Sigma\eta)$ for real $z$ and $\eta\in\mathbb R^d$.
- For a probability measure $\rho$ on $[0,1]$ with $1$ in its support and $L(q)=\log\int e^{qu}\,d\rho(u)$: $L$ is differentiable with $L'(q)$ the exponentially tilted mean of $u$, $L(q)/q\to1$ and $L'(q)\to1$ as $q\to+\infty$, and $L'(q)<1$ for every real $q$ unless $\rho=\delta_1$.
- A Gaussian law $N(z,V)$ determines its mean $z$ and covariance $V$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=114), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.1.3, (3.1.18)–(3.1.20), printed pp. 104–105, for the whole-line forced heat convolution; §3.2.4, (3.2.18)–(3.2.24), printed p. 111, for isotropic multidimensional heat evolution and its product Gaussian kernel.

The main result is derived here.
