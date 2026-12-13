# Continuous-time embeddings of a planar Gaussian transition

A time-one transition from each labeled point $x\in\mathbb R^2$ has law $N(Bx,Q)$. Assume $B$ is real, its spectral radius is less than one, and $Q=Q^\top>0$. Determine **all** autonomous linear-drift, constant-diffusion equations giving this transition:

$$\partial_t u=-\nabla\!\cdot(Ax\,u)+\tfrac12\sum_{i,j=1}^2 D_{ij}\partial_i\partial_j u,\qquad A\in\mathbb R^{2\times2},\quad D=D^\top\succeq0.$$

Here $D$ is the instantaneous covariance matrix, not half of it; the law starts at a point mass. We allow $D$ to be singular, and identify a diffusion by $D$, not by its choice of noise square root. We do not assume that $A$ is symmetric or that $B$ is normal.

First find the discrete stationary covariance and change coordinates:

$$S=\sum_{j=0}^\infty B^j Q(B^\top)^j,\qquad C=S^{-1/2} B S^{1/2}.$$

The list below gives matrices $L$ in the normalized coordinates. Each retained $L$ gives exactly one embedding and every embedding occurs:

$$A=S^{1/2}LS^{-1/2},\qquad D=S^{1/2}[-(L+L^\top)]S^{1/2}.$$

Write $\operatorname{sym}M=(M+M^\top)/2$ and use the Euclidean operator norm. The tests apply to $C$, not directly to a nonorthogonal eigenbasis of $B$.

- **Singular:** if $\det C=0$, the list is empty.
- **Two distinct real eigenvalues** $\lambda_1,\lambda_2$: if either is negative the list is empty. Otherwise put $P=(C-\lambda_2 I)/(\lambda_1-\lambda_2)$ and test the sole candidate $L=(\log\lambda_1)P+(\log\lambda_2)(I-P)$. Retain it exactly when $\operatorname{sym}L\preceq0$.
- **Repeated real eigenvalue, nonscalar matrix:** write $C=\lambda I+N$, $N^2=0$, $N\ne0$. A negative $\lambda$ gives no solution. For $\lambda>0$ the sole candidate is $L=(\log\lambda)I+N/\lambda$; again test $\operatorname{sym}L\preceq0$. In both real-root cases the test is an explicit symmetric $2\times2$ test: its trace is already negative, so nonnegative determinant suffices.
- **Nonreal eigenvalues:** write them as $r e^{\pm i\theta}$ with $0<r<1$, $0<\theta<\pi$. Put $h=-\log r$ and

$$J=(C/r-\cos\theta\,I)/\sin\theta,\qquad J^2=-I,\qquad s=\|\operatorname{sym}J\|.$$

The full list is $L=-hI+(\theta+2\pi n)J$ for the integers satisfying $s|\theta+2\pi n|\le h$. If $s=0$ all integers work; otherwise they range from $\lceil(-h/s-\theta)/(2\pi)\rceil$ to $\lfloor(h/s-\theta)/(2\pi)\rfloor$, with an inverted interval meaning no embedding.
- **Nonzero scalar matrix:** write $C=\sigma rI$ with $0<r<1$, $\sigma\in\{1,-1\}$ and $h=-\log r$. Include $-hI$ if $\sigma=1$. All other solutions are $L=-hI+\omega J$, with *any* real $J^2=-I$ and $\omega>0$ satisfying $\omega\|\operatorname{sym}J\|\le h$. For $\sigma=1$ the frequencies are $2\pi,4\pi,\ldots$; for $\sigma=-1$ they are $\pi,3\pi,\ldots$. Keeping positive frequencies and both orientations of $J$ avoids double counting.

For every admitted embedding the transition has a strictly positive density at **every** $t>0$, even when $D$ has rank one. In the nonreal and the rotational scalar lists the boundary $s|\omega|=h$ (with $s=\|\operatorname{sym}J\|$) is exactly the rank-one case; strict inequality gives full rank. Nonnormal strict contractions can have exactly $n$ embeddings for any prescribed finite integer $n\ge0$. If a second compatible transition is known at a positive irrational time, at most one embedding survives.

## Depends on

- [Exponential of a complex square matrix](../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md): the exponential is taken in the labeled Euclidean coordinates before the stated covariance change. Matrix orders below refer only to symmetric matrices, and $L$ always denotes a real logarithm, not necessarily the principal logarithm.

## Proof depends on

- [Eq multivariate Gaussian of char Fun eq](../../../Probability/distributions/continuous/multivariate-normal-distribution/eq-multivariate-gaussian-of-char-fun-eq.md): the Fourier transform of the probability solution from $x$ (negative exponential convention) is

$$\exp\!\left(-i\xi^\top e^{tA}x-\tfrac12\xi^\top V_t\xi\right),\qquad V_t=\int_0^t e^{uA} D e^{uA^\top}du.$$

Indeed the transformed equation is $\partial_t\phi=(A^\top\xi)\cdot\nabla_\xi\phi-\tfrac12\xi^\top D\xi\,\phi$. Integrating along $\xi(\tau)=e^{(t-\tau)A^\top}\xi$ from the initial transform $e^{-i\xi(0)^\top x}$ gives the formula. This can equivalently be verified weakly by differentiation against smooth rapidly decreasing tests, including degenerate $V_t$; the associated backward test along these characteristics gives uniqueness (for compactly supported smooth frequency tests the transported tests still have compact support). The conjugate sign convention for characteristic functions describes the same Gaussian. Thus the forward parameters are $e^{A}$ and $V_1$; knowledge of the law for every starting point determines both.
- [Stability is preserved by exact sampling](sampled-stability-of-linear-systems.md): any embedding is stable in continuous time because $e^A=B$ is stable. In particular $e^{tA}$ decays exponentially up to a polynomial, by the Jordan form. The stationary covariance integral $\int_0^\infty e^{uA}D e^{uA^\top}du$ therefore converges. Splitting it into unit intervals gives the stated series $S$ with $Q=V_1$. Differentiating the integrand and using its vanishing limit gives $AS+SA^\top=-D$. No choice of $D$ remains once $A$ is known.
- [Discrete Lyapunov equation for convergent matrices](../../ordinary-differential-equations/stability-of-linear-systems/discrete-lyapunov-equation.md): the series converges even before an embedding is known, since stable powers decay at an exponential rate times a polynomial. It is positive definite since its first term is $Q$, and $S-BSB^\top=Q$. It is the unique solution: iteration of the homogeneous equation gives $X=B^jX(B^\top)^j\to0$. Thus $I-CC^\top=S^{-1/2}QS^{-1/2}>0$, so $C$ is a strict contraction. Necessity of $e^L=C$ and $\operatorname{sym}L\preceq0$ now follows by conjugation. Conversely take any real logarithm satisfying this inequality, define $(A,D)$ as stated, and integrate the negative derivative of $e^{uA} S e^{uA^\top}$ from zero to one. It gives $V_1=S-BSB^\top=Q$, so the logarithm test is sufficient.

To enumerate the logarithms, $L$ commutes with $e^L=C$, and an exponential is invertible. For distinct real roots it preserves both real eigenlines, so the scalar real exponents on them must be the real logarithms of positive eigenvalues. The spectral projector formula gives exactly that candidate. For $C=\lambda I+N$ with nonzero nilpotent $N$, the commutant is $\{aI+bN\}$: take a vector $v$ with $Nv\ne0$ and determine a commuting map by its action on $v,Nv$. Exponentiation gives $e^a(I+bN)$ and forces the stated result. For nonreal eigenvalues use Cayley–Hamilton to obtain $J^2=-I$. The same commutant argument in the real basis $v,Jv$ gives $L=aI+bJ$, with $e^L=e^a(\cos b\,I+\sin b\,J)$. Since $I,J$ are independent, coefficient comparison forces $a=-h$ and $b=\theta+2\pi n$. The symmetric part of $J$ is traceless (its eigenvalues as a real complex structure are conjugate $\pm i$, so $\operatorname{tr}J=0$); its symmetric part thus has eigenvalues $\pm s$. This yields precisely the frequency budget and the rank statements.

If $C$ is scalar, one cannot restrict its commutant. If $L$ has real eigenvalues, their real exponentials must both equal the scalar, forcing that scalar to be positive and the eigenvalues equal. A nonzero nilpotent part would survive exponentiation; hence $L=-hI$. Otherwise its eigenvalues are $a\pm i\omega$, $\omega>0$, so $J=(L-aI)/\omega$ is real with $J^2=-I$. Exponentiation gives the scalar only at $\sin\omega=0$, with the appropriate parity of $\omega/\pi$ and $a=-h$. The symmetric-part criterion follows as before.
- [The multivariate Gaussian density](../../../Probability/distributions/continuous/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-eq-with-density.md): the positive definite covariance criterion for a positive Gaussian density is satisfied here even when $D$ is singular. If a nonzero vector $v$ annihilated $V_t$ in quadratic form at some $t>0$, then the continuous nonnegative integrand $\|D^{1/2}e^{uA^\top}v\|^2$ would vanish on $[0,t]$. Each component of $D^{1/2}e^{uA^\top}v$ is real analytic in $u$, so the vector would vanish on $[0,1]$, contradicting $v^\top Qv>0$. This proves strict positivity at every positive time. The matrices listed cannot have $D=0$ since $Q>0$.

For the exact counts fix $\theta=\pi/2$ and take $J=\left(\begin{smallmatrix}0&-k\\1/k&0\end{smallmatrix}\right)$, $k>1$. Then $s=(k-1/k)/2>0$ ranges over all positive values, and $C=e^{-h}J$ is nonnormal with norm $e^{-h}k$. Choose $h=sR$ with $R>0$. The distances $|\pi/2+2\pi j|$ in increasing order are $\pi/2,3\pi/2,5\pi/2,\ldots$, each attained once. For $n\ge1$ take $R$ strictly between entries $n$ and $n+1$, and for $n=0$ take $0<R<\pi/2$. In each case choose $s$ so large that $sR>\log k=\operatorname{arsinh}s$ (the latter grows only logarithmically). Then $C$ is a strict contraction. With $B=C$ and $Q=I-CC^\top$ its unique discrete covariance is $I$, so exactly $n$ embeddings survive, including the possibility of none. Taking $R=\pi/2$ and large $s$ instead realizes a rank-one diffusion at an admitted boundary. This shows why positivity of sampled noise is not an instantaneous ellipticity test.

Finally suppose the second measured mean map is $B_\tau$ at $\tau>0$ irrational. For given candidates check $e^{\tau A}=B_\tau$ and, for a specified second covariance, check $Q_\tau=S-B_\tau S B_\tau^\top$. If two candidates survive, their groups agree at all $m+n\tau$ for integers $m,n$: use products and inverses of the two common mean maps. This subgroup is dense in $\mathbb R$, so continuity and differentiation at zero give identical $A$. The time-one covariance then gives identical $D$. This uses inverses of the mean matrices only, not negative-time Markov kernels.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=195), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.2, Theorem 5.2.3(iii)–(iv), printed pp. 185–186, for the derivative and multiplication rules of the one-dimensional Fourier transform; Definition 5.2.A.1, printed p. 189, for the multidimensional transform convention. The Gaussian forward calculation, continuous-time embedding classification, alias counts, positive-time density test and second-time uniqueness are deductions here.
