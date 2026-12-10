# Wilson–Cowan mean convergence for all times

This page concerns how close a stochastic microscopic neural field model stays, on average, to the deterministic Wilson–Cowan field over the whole positive time axis, not only on a finite interval, measured in a weak Sobolev dual norm. This matters when one reads the long-time behaviour of the stochastic model from the deterministic limit.

**Macroscopic model.** On a bounded domain $D\subset\mathbb R^d$ with Lipschitz boundary, the Wilson–Cowan neural field is

$$\tau\,\partial_t\nu(t,x)=-\nu(t,x)+f\Bigl(\int_D w(x,y)\nu(t,y)\,dy+I(t,x)\Bigr),$$

with $\tau>0$, $w\in L^2(D\times D)$, input $I$, and a gain function $f\ge 0$ that is bounded and globally Lipschitz. We write $\nu(t)=\nu(t,\cdot)\in L^2(D)$ for its solution with initial value $\nu(0)\in L^2(D)$.

**Microscopic model.** For each $n$, partition (most of) $D$ into $P(n)$ non-overlapping subdomains $D_{k,n}$, $k=1,\dots,P(n)$. Each $D_{k,n}$ has volume $|D_{k,n}|$ and indicator function $\mathbf 1_{D_{k,n}}$. The $k$-th subdomain holds $l(k,n)$ neurons, of which $\Theta^{k,n}_t$ are active at time $t$. With averaged weights $\bar W^n_{kj}=|D_{k,n}|^{-1}\int_{D_{k,n}}\int_{D_{j,n}}w(x,y)\,dy\,dx$, averaged input $\bar I_{k,n}(t)=|D_{k,n}|^{-1}\int_{D_{k,n}}I(t,x)\,dx$ and activation rate $\bar f_{k,n}(\theta,t)=f\bigl(\sum_j\bar W^n_{kj}\theta_j/l(j,n)+\bar I_{k,n}(t)\bigr)$, the count $\theta_k$ decreases by one at rate $\theta_k/\tau$ and increases by one at rate $l(k,n)\bar f_{k,n}/\tau$. Embed the process in $L^2(D)$ by $\nu^n_t=\sum_k\frac{\Theta^{k,n}_t}{l(k,n)}\mathbf 1_{D_{k,n}}$. $\mathbb E$ denotes expectation for the $n$-th model.

**Sobolev dual norms.** For $\alpha\ge0$, $H^{\alpha}(D)$ is the Sobolev space of order $\alpha$ (for non-integer $\alpha$ the interpolating Besov space), with $H^0(D)=L^2(D)$. $H^{-\alpha}(D)$ is the dual space of $H^{\alpha}(D)$. Because $L^2(D)$ is continuously embedded in $H^{-\alpha}(D)$, the difference $\nu^n_t-\nu(t)$ has an $H^{-\alpha}(D)$ norm, which is weaker than its $L^2(D)$ norm. Convergence in mean of $\nu^n_t$ to $\nu(t)$ in a norm means that the expectation of the norm of $\nu^n_t-\nu(t)$ tends to zero as $n\to\infty$.

**Regularity of the input.** The additional regularity of $I$ is that $I\in L^2_{\mathrm{loc}}(\mathbb R_+,H^1(D))$, that is, $I$ is square integrable in $H^1(D)$ over bounded time intervals, and that its first spatial derivatives are bounded in $L^2(D)$ for almost all $t\ge0$, $\|\nabla_x I\|_{L^\infty(\mathbb R_+,L^2(D))}<\infty$.

**Theorem.** Assume the hypotheses of the [Wilson–Cowan neural field law of large numbers](wilson-cowan-neural-field-law-of-large-numbers.md). Under additional regularity of $I$, the convergence in mean holds uniformly over all $t\ge 0$ in the weaker norm of $H^{-\alpha}(D)$, $\alpha\ge 0$.

## Depends on

- [Wilson–Cowan neural field law of large numbers](wilson-cowan-neural-field-law-of-large-numbers.md)

## Proof depends on

None.

## Sources

- M. G. Riedler and E. Buckwar, "Laws of large numbers and Langevin approximations for stochastic neural field equations", Journal of Mathematical Neuroscience 3 (2013) 1, <https://doi.org/10.1186/2190-8567-3-1>, PMCID PMC3582461. Theorem 2.2 (Sect. 2.1).
