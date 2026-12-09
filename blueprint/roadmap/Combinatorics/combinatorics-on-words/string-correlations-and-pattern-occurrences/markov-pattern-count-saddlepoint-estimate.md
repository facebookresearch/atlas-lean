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

## Proof

Let $G_K(z)=\mathbb E[z^{O_n}]$. Under the exponential tilt at $t$, the probability generating function is $G_K(e^t z)/G_K(e^t)$. Near $z=1$ the simple eigenprojection gives a quasi-power with base $\lambda(t+\log z)/\lambda(t)$ and an analytic amplitude. The spectral condition gives a geometric bound on arcs of the unit circle away from $1$. Both estimates are uniform on the compact interval of tilts: the Perron eigenvalue stays simple, the amplitude is bounded away from zero there, and the variance slope stays positive. The quasi-power local limit theorem applies, with tilted mean $K\kappa'(t)+O(1)$ and variance $K\kappa''(t)+O(1)$. Since $r=K\kappa'(t)$, its tilted probability is $(2\pi K\kappa''(t))^{-1/2}(1+O(K^{-1/2}))$. Undoing the tilt multiplies this by $G_K(e^t)e^{-tr}$, which retains the leading amplitude $A(t)$. If the generating function has the stated dominant pole, its coefficient growth is $e^{-K\rho(t)}$ up to a nonzero leading factor, so comparison with the Perron term identifies the rate functions.

## Sources

- M. Régnier and W. Szpankowski, *On Pattern Frequency Occurrences in a Markovian Sequence*, Algorithmica 22 (1998), 631–649, Theorem 2.2(iv), equations (24)–(27) and §3.3C–D, <https://doi.org/10.1007/PL00009244>: the pattern-specific root and tilt. The conditional estimate here keeps the amplitude of the dominant term (47) and states the tilted spectral condition explicitly.
- P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009, Theorem IX.14, pp. 696–697, and the exponential-family change of measure in equation (91), p. 701, <https://ac.cs.princeton.edu/home/AC.pdf>. The stated remainder uses the local-limit bound on the tilted law.
