# Saddlepoint estimates for large deviations of Markov pattern counts

Use the [finite suffix transition matrix](pattern-count-lattice-local-limit.md) $B(t)$ tilted by the count of completed copies of a fixed positive-probability pattern, and $K=n-m+1$. The text is stationary with primitive transition matrix. For real $t$, let $\lambda(t)>0$ be the Perron eigenvalue of $B(t)$ and $\kappa(t)=\log\lambda(t)$. Let $A(t)>0$ be the coefficient of $\lambda(t)^K$ in the leading eigenprojection of $\mu B(t)^K\mathbf1$, where $\mu$ is the initial suffix law. Equivalently, if $u(t),v(t)$ are positive left and right eigenvectors with $uv=1$, then $A(t)=(\mu v)(u\mathbf1)$.

Restrict $t$ to a compact interval on which $\kappa''(t)>0$ and $\operatorname{spr}B(t+i\theta)<\lambda(t)$ for $0<|\theta|\le\pi$. For an integer count $r$ put $a=r/K$ and take a real saddle $t$ in that interval with $a=\kappa'(t)$. Define $I(a)=at-\kappa(t)$. Then, uniformly for such counts and saddles as $K\to\infty$,

$$
\Pr(O_n=r)=\frac{A(t)e^{-KI(a)}}{\sqrt{2\pi K\kappa''(t)}}\bigl(1+O(K^{-1/2})\bigr).
$$

A positive simple dominant pole of the [bivariate generating function](markov-pattern-count-generating-functions.md) written as $z=e^{\rho(t)}$ solves $1-e^tM_H(e^{\rho(t)})=0$, provided this factor supplies the pole without cancellation. In that case $\kappa(t)=-\rho(t)$, so the saddle is $a=-\rho'(t)$ and the rate is $at+\rho(t)$. These are local probabilities at an integer count in a regular tilted regime; the statement does not cover endpoints of the attainable count range, lattice obstructions or a moving pattern.

## Depends on

- [Local limits for overlapping pattern counts under a lattice condition](pattern-count-lattice-local-limit.md): the finite tilted suffix matrix and the meaning of the lattice condition.
- [Generating functions for overlapping Markov pattern counts](markov-pattern-count-generating-functions.md): the bivariate generating function and $M_H$.

## Sources

- M. Régnier and W. Szpankowski, *On Pattern Frequency Occurrences in a Markovian Sequence*, Algorithmica 22 (1998), 631–649, Theorem 2.2(iv), equations (24)–(27) and §3.3C–D, <https://doi.org/10.1007/PL00009244>: the pattern-specific root and tilt. The conditional estimate here keeps the amplitude of the dominant term (47) and states the tilted spectral condition explicitly.
- P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009, Theorem IX.14, pp. 696–697, and the exponential-family change of measure in equation (91), p. 701, <https://ac.cs.princeton.edu/home/AC.pdf>. The stated remainder uses the local-limit bound on the tilted law.
