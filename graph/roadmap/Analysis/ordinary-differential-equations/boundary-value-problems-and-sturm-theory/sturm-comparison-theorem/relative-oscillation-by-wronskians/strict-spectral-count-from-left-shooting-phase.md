# The strict spectral count from the left shooting phase

**Lemma (Teschl, §5.5, Lemma 5.16, left-phase expression in (5.91), p. 169).** Let $L u=r^{-1}(-(pu')'+qu)$ on a finite interval $[a,b]$, with real $p\in C^1([a,b])$, $q,r\in C([a,b])$, and $p,r>0$. Impose the condition $\cos\eta\,u-\sin\eta\,pu'=0$ at each endpoint, with $\eta=\alpha\in[0,\pi)$ at $a$ and $\eta=\beta\in(0,\pi]$ at $b$.

For real $\lambda$, let $u_a$ solve $Lu_a=\lambda u_a$ with $(u_a(a),p(a)u_a'(a))=(\sin\alpha,\cos\alpha)$. Write $(u_a,pu_a')=\rho_a(\sin\theta_a,\cos\theta_a)$ with $\rho_a>0$ and continuous phase $\theta_a(\lambda,x)$ fixed by $\theta_a(\lambda,a)=\alpha$. The number $N^{<}(\lambda)$ of eigenvalues of $L$ strictly below $\lambda$ is

$$N^{<}(\lambda)=\left\lceil\frac{\theta_a(\lambda,b)-\beta}{\pi}\right\rceil.$$

The phase at $b$ is strictly increasing in the spectral parameter and takes the value $\beta+n\pi$ at the eigenvalue with index $n$, starting at $n=0$. Thus the strict count includes exactly the levels strictly below $\theta_a(\lambda,b)$. If the phase equals one of the levels, the ceiling returns its index, counting only the earlier levels.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](../../sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/separated-boundary-operator.md)
- [Prüfer coordinates of a nonzero solution](../../../../numerical-analysis/discretization-of-differential-equations/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/prufer-radius-and-continuous-phase.md)

## Proof depends on

- [Endpoint Prüfer phases at the ordered Sturm–Liouville eigenvalues](endpoint-prufer-phases-at-eigenvalues.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=179), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §5.4, (5.55) and (5.62), pp. 156, 158; §5.5, monotonicity preceding (5.89), p. 168, and Lemma 5.16, (5.91)–(5.92), p. 169.
