# Diaconis-Khare-Saloff-Coste theorem: Gibbs samplers diagonalized by orthogonal polynomials

Two-component Gibbs samplers for exponential families with conjugate priors are, under H1–H3, diagonalized by orthogonal polynomials, giving explicit eigenvalues and sharp convergence rates.

**Theorem (Diaconis–Khare–Saloff-Coste).** Let $P(dx,d\theta)=f_\theta(x)\mu(dx)\pi(d\theta)$ be a joint law of an observation $X$ and a real parameter $\theta$, let $m$ be the marginal of $X$, and let $c=\#\operatorname{supp}(m)\in\{1,2,\dots\}\cup\{\infty\}$, with $\operatorname{supp}(\pi)$ infinite. Assume:

- (H1) $\int e^{\alpha_1|x|+\alpha_2|\theta|}P(dx,d\theta)<\infty$ for some $\alpha_1,\alpha_2>0$;
- (H2) for $0\le k<c$, $E_\theta(X^k)$ is a polynomial in $\theta$ of degree $k$ with leading coefficient $\eta_k>0$;
- (H3) for $0\le k<\infty$, $E_x(\theta^k)=E[\theta^k\mid X=x]$ is a polynomial in $x$ of degree $k$ with leading coefficient $\mu_k>0$.

Let $p_k$ ($0\le k<c$) and $q_k$ ($0\le k<\infty$) be the monic orthogonal polynomials of $L^2(m)$ and $L^2(\pi)$, which exist and are complete by (H1). Then the $x$-chain of the two-component Gibbs sampler, with kernel $k(x,dx')=\int\pi(d\theta\mid x)f_\theta(x')\mu(dx')$, has eigenvalues $\beta_k=\eta_k\mu_k$ with eigenfunctions $p_k$, $0\le k<c$; the $\theta$-chain has eigenvalues $\eta_k\mu_k$ with eigenfunctions $q_k$ for $k<c$ and $0$ for $k\ge c$.

In particular, for $X\mid\theta\sim\mathrm{Binomial}(n,\theta)$ and $\theta\sim\mathrm{Beta}(a,b)$, $a,b>0$, the $x$-chain on $\{0,\dots,n\}$ has eigenvalues

$$
\beta_0=1,\qquad\beta_j=\frac{n(n-1)\cdots(n-j+1)}{(n+a+b)(n+a+b+1)\cdots(n+a+b+j-1)},\quad1\le j\le n,
$$

with the Hahn polynomials orthogonal for the beta-binomial law as eigenfunctions, and from $x$ the chi-square distance after $\ell$ steps is $\sum_{j=1}^n\beta_j^{2\ell}p_j(x)^2/\|p_j\|^2_{L^2(m)}$.

Exponential moments (H1) suffice for the completeness used here; they are not claimed to be necessary. A gamma observation with a conjugate gamma prior on its rate has a marginal with only finitely many moments, so its $L^2$ space does not contain polynomials of every degree; such cases are excluded. The finite-state beta–binomial case needs no completeness argument.

## Expansion

Show that the $x$-chain kernel maps polynomials of degree $k$ to polynomials of degree at most $k$, with leading coefficient multiplied by $\eta_k\mu_k$, by composing (H2) and (H3). Since the chain is reversible with respect to $m$, the monic orthogonal polynomials are eigenfunctions, with eigenvalues read off from leading coefficients; completeness of polynomials in $L^2(m)$ under (H1) gives the full spectral decomposition, and the $\theta$-chain is treated symmetrically. For the beta–binomial case compute $\eta_k=n(n-1)\cdots(n-k+1)$ from binomial factorial moments and $\mu_k=1/((n+a+b)\cdots(n+a+b+k-1))$ from the Beta$(a+x,b+n-x)$ posterior moments, and write the chi-square distance by the spectral decomposition in the finite space.

## Depends on

- [Gibbs sampling leaves the target stationary](../../markov-chain-monte-carlo/invariant-gibbs-kernel.md)

## Proof depends on

- [Gibbs sampling leaves the target stationary](../../markov-chain-monte-carlo/invariant-gibbs-kernel.md)
- [Beta–binomial conjugacy](../../conjugate-priors/posterior-binomial-kernel-beta-measure.md)

## Sources

- P. Diaconis, K. Khare and L. Saloff-Coste, *Gibbs sampling, exponential families and orthogonal polynomials*, Statistical Science 23(2) (2008), 151–178, Sections 3–4, <https://doi.org/10.1214/07-STS252>.
