# Saddlepoint estimates for large deviations of Markov pattern counts

Use the [finite suffix transition matrix](pattern-count-lattice-local-limit.md) $B(t)$ tilted by the count of completed copies of a fixed positive-probability pattern, and $K=n-m+1$. The text is stationary with primitive transition matrix. For real $t$, let $\lambda(t)>0$ be the Perron eigenvalue of $B(t)$ and $\kappa(t)=\log\lambda(t)$. Let $A(t)>0$ be the coefficient of $\lambda(t)^K$ in the leading eigenprojection of $\mu B(t)^K\mathbf1$, where $\mu$ is the initial suffix law. Equivalently, if $u(t),v(t)$ are positive left and right eigenvectors with $uv=1$, then $A(t)=(\mu v)(u\mathbf1)$.

Restrict $t$ to a compact interval on which $\kappa''(t)>0$ and $\operatorname{spr}B(t+i\theta)<\lambda(t)$ for $0<|\theta|\le\pi$. For an integer count $r$ put $a=r/K$ and take a real saddle $t$ in that interval with $a=\kappa'(t)$. Define $I(a)=at-\kappa(t)$. Then, uniformly for such counts and saddles as $K\to\infty$,

$$
\Pr(O_n=r)=\frac{A(t)e^{-KI(a)}}{\sqrt{2\pi K\kappa''(t)}}\bigl(1+O(K^{-1})\bigr).
$$

A positive simple dominant pole of the [bivariate generating function](markov-pattern-count-generating-functions.md) written as $z=e^{\rho(t)}$ solves $1-e^tM_H(e^{\rho(t)})=0$, provided this factor supplies the pole without cancellation. In that case $\kappa(t)=-\rho(t)$, so the saddle is $a=-\rho'(t)$ and the rate is $at+\rho(t)$. These are local probabilities at an integer count in a regular tilted regime; the statement does not cover endpoints of the attainable count range, lattice obstructions or a moving pattern.

## Depends on

- [Local limits for overlapping pattern counts under a lattice condition](pattern-count-lattice-local-limit.md): the finite tilted suffix matrix and the meaning of the lattice condition.

## Proof depends on

- [Generating functions for overlapping Markov pattern counts](markov-pattern-count-generating-functions.md): identification of the simple pole in the probability series.

## Proof

In the coefficient integral for $\Pr(O_n=r)$, tilt by $t$ and divide by $\lambda(t)^K e^{-tr}$. The integral away from a neighborhood of $\theta=0$ is exponentially small by the spectral condition, uniformly on the compact interval. On the remaining arc the eigenprojection gives $A(t+i\theta)e^{K(\kappa(t+i\theta)-\kappa(t)-ia\theta)}$ up to a geometric error. The saddle equation cancels the linear term. After scaling by $\sqrt K$, the Gaussian integral gives the leading term. The first corrections, from the linear amplitude and cubic exponent, are odd and integrate to zero on the symmetric arc. The analytic Taylor remainders are bounded by integrable polynomials times a Gaussian at order $K^{-1}$. This keeps the initial and terminal amplitude, which does not disappear under an exponential change of measure. If the generating function has the stated dominant pole, its coefficient growth is $e^{-K\rho(t)}$ up to a nonzero leading factor, so comparison with the Perron term identifies the rate functions.

## Sources

- M. Régnier and W. Szpankowski, *On Pattern Frequency Occurrences in a Markovian Sequence*, Algorithmica 22 (1998), 631–649, Theorem 2.2(iv), equations (24)–(27) and §3.3C–D, <https://doi.org/10.1007/PL00009244>: the pattern-specific root and tilt. The conditional estimate here keeps the amplitude of the dominant term (47) and states the tilted spectral condition explicitly.
- H.-K. Hwang, *Large deviations of combinatorial distributions. II. Local limit theorems*, Annals of Applied Probability 8 (1998), 163–181, <https://doi.org/10.1214/aoap/1027961038>: the analytic saddlepoint method used for local probabilities.
