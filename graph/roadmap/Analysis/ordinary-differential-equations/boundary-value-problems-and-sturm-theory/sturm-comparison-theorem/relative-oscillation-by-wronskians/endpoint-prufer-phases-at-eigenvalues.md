# Endpoint Prüfer phases at the ordered Sturm–Liouville eigenvalues

**Lemma (Teschl, §5.5, Lemma 5.16, (5.92), p. 169).** Let $L u=r^{-1}(-(pu')'+qu)$ on a finite interval $[a,b]$, with real $p\in C^1([a,b])$, $q,r\in C([a,b])$, and $p,r>0$. Impose separated boundary conditions with angles $\alpha\in[0,\pi)$ at $a$ and $\beta\in(0,\pi]$ at $b$: at an endpoint with angle $\eta$, require $\cos\eta\,u-\sin\eta\,pu'=0$.

For real $\lambda$, let $u_a(\lambda,\cdot)$ and $u_b(\lambda,\cdot)$ solve $Lu=\lambda u$ with states $(u,pu')$ equal to $(\sin\alpha,\cos\alpha)$ at $a$ and $(\sin(\beta-\pi),\cos(\beta-\pi))$ at $b$, respectively. Write their states as $\rho_c(\sin\theta_c,\cos\theta_c)$ with $\rho_c>0$ for $c\in\{a,b\}$, choosing the continuous phases with $\theta_a(\lambda,a)=\alpha$ and $\theta_b(\lambda,b)=\beta-\pi$. If $E_0<E_1<\cdots$ are the eigenvalues of $L$, then for every integer $n\ge 0$,

$$\theta_a(E_n,b)=\beta+n\pi,\qquad \theta_b(E_n,a)=\alpha-(n+1)\pi.$$

The boundary condition at the opposite endpoint is met when the phase equals its boundary angle modulo $\pi$. As $\lambda$ increases, the left phase at $b$ increases and the right phase at $a$ decreases, both with limit $0$ as $\lambda\to-\infty$. The first matching levels are therefore $\beta$ for the left shot and $\alpha-\pi$ for the right shot. Each subsequent eigenvalue reaches the next matching level in the corresponding direction.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](../../sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/separated-boundary-operator.md)
- [Prüfer coordinates of a nonzero solution](../../../../numerical-analysis/discretization-of-differential-equations/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/prufer-radius-and-continuous-phase.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=179), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §5.4, (5.55) and (5.62), pp. 156, 158; §5.5, (5.81), p. 166, (5.89) and Lemma 5.15, (5.90), p. 168, and Lemma 5.16, (5.92), p. 169.
