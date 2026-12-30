# Continuous-time embeddings of a planar Gaussian transition

A time-one transition from each labeled point $x\in\mathbb R^2$ has law $N(Bx,Q)$. Assume $B$ is real, its spectral radius is less than one, and $Q=Q^\top>0$. Determine **all** autonomous linear-drift, constant-diffusion equations giving this transition:

$$\partial_t u=-\nabla\!\cdot(Ax\,u)+\tfrac12\sum_{i,j=1}^2 D_{ij}\partial_i\partial_j u,\qquad A\in\mathbb R^{2\times2},\quad D=D^\top\succeq0.$$

Here $D$ is the instantaneous covariance matrix, not half of it; the law starts at a point mass. We allow $D$ to be singular, and identify a diffusion by $D$, not by its choice of noise square root. We do not assume that $A$ is symmetric or that $B$ is normal.

A solution from $\delta_x$ is a family $(\mu_t)_{t\ge0}$ of probability measures on $\mathbb R^2$ with $\mu_0=\delta_x$, weakly continuous in $t$, with $\int|y|^2\,d\mu_t(y)$ bounded on bounded time intervals, such that for every $f\in C_c^\infty(\mathbb R^2)$ and $t\ge0$

$$\int f\,d\mu_t=f(x)+\int_0^t\!\!\int\Big((Ay)\cdot\nabla f(y)+\tfrac12\sum_{i,j=1}^2D_{ij}\partial_i\partial_jf(y)\Big)\,d\mu_\tau(y)\,d\tau.$$

Each such equation has exactly one solution from each $\delta_x$; its law at time $t$ is the time-$t$ transition from $x$. The pair $(A,D)$ is an embedding when the time-one transition from every $x$ is $N(Bx,Q)$. Gaussian laws $N(m,V)$ with singular $V\succeq0$ are allowed.

First find the discrete stationary covariance and change coordinates (the series converges to a positive definite matrix, and $S^{1/2}$ is its positive definite square root):

$$S=\sum_{j=0}^\infty B^j Q(B^\top)^j,\qquad C=S^{-1/2} B S^{1/2}.$$

Write $\operatorname{sym}M=(M+M^\top)/2$, write $X\preceq Y$ when $Y-X$ is positive semidefinite, and use the Euclidean operator norm. The list below gives the real logarithms $L$ of $C$ (real matrices with $e^L=C$) that satisfy $\operatorname{sym}L\preceq0$. Each retained $L$ gives exactly one embedding and every embedding occurs:

$$A=S^{1/2}LS^{-1/2},\qquad D=S^{1/2}[-(L+L^\top)]S^{1/2}.$$

The tests apply to $C$, not directly to a nonorthogonal eigenbasis of $B$.

- **Singular:** if $\det C=0$, the list is empty.
- **Two distinct real eigenvalues** $\lambda_1,\lambda_2$: if either is negative the list is empty. Otherwise put $P=(C-\lambda_2 I)/(\lambda_1-\lambda_2)$ and test the sole candidate $L=(\log\lambda_1)P+(\log\lambda_2)(I-P)$. Retain it exactly when $\operatorname{sym}L\preceq0$.
- **Repeated real eigenvalue, nonscalar matrix:** write $C=\lambda I+N$, $N^2=0$, $N\ne0$. A negative $\lambda$ gives no solution. For $\lambda>0$ the sole candidate is $L=(\log\lambda)I+N/\lambda$; again test $\operatorname{sym}L\preceq0$. In both real-root cases the test is an explicit symmetric $2\times2$ test: its trace is already negative, so nonnegative determinant suffices.
- **Nonreal eigenvalues:** write them as $r e^{\pm i\theta}$ with $0<r<1$, $0<\theta<\pi$. Put $h=-\log r$ and

$$J=(C/r-\cos\theta\,I)/\sin\theta,\qquad J^2=-I,\qquad s=\|\operatorname{sym}J\|.$$

The full list is $L=-hI+(\theta+2\pi n)J$ for the integers satisfying $s|\theta+2\pi n|\le h$. If $s=0$ all integers work; otherwise they range from $\lceil(-h/s-\theta)/(2\pi)\rceil$ to $\lfloor(h/s-\theta)/(2\pi)\rfloor$, with an inverted interval meaning no embedding.
- **Nonzero scalar matrix:** write $C=\sigma rI$ with $0<r<1$, $\sigma\in\{1,-1\}$ and $h=-\log r$. Include $-hI$ if $\sigma=1$. All other solutions are $L=-hI+\omega J$, with *any* real $J^2=-I$ and $\omega>0$ satisfying $\omega\|\operatorname{sym}J\|\le h$. For $\sigma=1$ the frequencies are $2\pi,4\pi,\ldots$; for $\sigma=-1$ they are $\pi,3\pi,\ldots$. Keeping positive frequencies and both orientations of $J$ avoids double counting.

For every admitted embedding the transition has a strictly positive density at **every** $t>0$, even when $D$ has rank one. In the nonreal and the rotational scalar lists the boundary $s|\omega|=h$ (with $s=\|\operatorname{sym}J\|$) is exactly the rank-one case; strict inequality gives full rank. For every integer $n\ge0$ there are a nonnormal strict contraction $B$ and a matrix $Q$ as above with exactly $n$ embeddings. If the time-$\tau$ transition from every $x$ is also known at a positive irrational time $\tau$, at most one embedding has it.

## Depends on

- [Exponential of a complex square matrix](../../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md)
- [Existence of matrix logarithms](../../../ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/matrix-logarithm-existence.md)
- [The Stein equation: series solution and uniqueness](../../../ordinary-differential-equations/stability-and-bifurcation/stability-of-linear-systems/stein-equation-series-solution-and-uniqueness.md)
- [Eq multivariate Gaussian of char Fun eq](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/eq-multivariate-gaussian-of-char-fun-eq.md)
- [The multivariate Gaussian density](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-eq-with-density.md)

## Proof depends on

- [Stability is preserved by exact sampling](sampled-stability-of-linear-systems.md)
- [Stationary law of a linear stochastic system and the Lyapunov equation](../../../../Probability/stochastic-calculus/multidimensional-ornstein-uhlenbeck-process/stationary-law-of-a-linear-stochastic-differential-equation-and-the-lyapunov-equation.md)
- [Discrete Lyapunov equation for convergent matrices](../../../ordinary-differential-equations/stability-and-bifurcation/stability-of-linear-systems/discrete-lyapunov-equation.md)
- [Cayley–Hamilton theorem for endomorphisms of finite free modules](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/cayley-hamilton-theorem/aeval-self-charpoly.md)

## Expansion

A good expansion links:

- The weak forward equation with linear drift $Ax$ and constant diffusion $D$: from $\delta_x$ it has exactly one solution, and its law at time $t$ is $N(e^{tA}x,\int_0^te^{uA}De^{uA^\top}du)$.
- Uniqueness theorem for characteristic functions: a probability measure on $\mathbb R^2$ is determined by its characteristic function.
- Embeddings of a Gaussian transition correspond to the real logarithms $L$ of $C$ with $\operatorname{sym}L\preceq0$, through $A=S^{1/2}LS^{-1/2}$ and $D=S^{1/2}[-(L+L^\top)]S^{1/2}$.
- Classification of the real logarithms of a real $2\times2$ matrix: distinct real, repeated real nonscalar, nonreal and scalar eigenvalue cases.
- Rank of $D$ in the nonreal and rotational scalar cases: rank one exactly on the boundary $s|\omega|=h$.
- Positive definiteness of the integrated covariance at every positive time once it is positive definite at time one.
- Density of the subgroup $\mathbb Z+\tau\mathbb Z$ of $\mathbb R$ for irrational $\tau$.
- Definition page: the positive definite square root of a positive definite real symmetric matrix.
- [Characteristic function of a measure](../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Lévy's continuity theorem](../../../../Probability/characteristic-functions/levy-continuity-theorem/levy-continuity-of-char-fun.md)
- [Spectral radius formula in a complex Banach algebra](../../../operator-algebras/banach-algebras-and-functional-calculus/spectral-radius-formula.md)

## Sources

- The main result is derived here. The definitions it uses are those of the pages under Depends on.
