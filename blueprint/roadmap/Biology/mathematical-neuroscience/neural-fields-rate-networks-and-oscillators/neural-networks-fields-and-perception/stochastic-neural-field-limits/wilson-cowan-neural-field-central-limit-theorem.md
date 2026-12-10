# Wilson–Cowan neural field central limit theorem

This page concerns the internal fluctuations of the stochastic microscopic neural field models that converge to the Wilson–Cowan equation. It asks what limit the martingale part of these jump processes has after the right rescaling. This limit is the basis for a Langevin approximation of the neural field.

**Macroscopic model.** On a bounded domain $D\subset\mathbb R^d$ with Lipschitz boundary, the Wilson–Cowan neural field is

$$\tau\,\partial_t\nu(t,x)=-\nu(t,x)+f\Bigl(\int_D w(x,y)\nu(t,y)\,dy+I(t,x)\Bigr),$$

with $\tau>0$, $w\in L^2(D\times D)$, input $I$, and a gain function $f\ge 0$ that is bounded and globally Lipschitz. We write $\nu(t)=\nu(t,\cdot)\in L^2(D)$ for its solution with initial value $\nu(0)\in L^2(D)$.

**Microscopic model.** For each $n$, partition (most of) $D$ into $P(n)$ non-overlapping, measurable and convex subdomains $D_{k,n}$, $k=1,\dots,P(n)$. Here "most of" means that the part of $D$ which the subdomains leave uncovered has vanishing volume in the limit, $\lim_{n\to\infty}|D\setminus\bigcup_{k=1}^{P(n)}D_{k,n}|=0$. Each $D_{k,n}$ has volume $|D_{k,n}|$ and indicator function $\mathbf 1_{D_{k,n}}$. The $k$-th subdomain holds $l(k,n)$ neurons, of which $\Theta^{k,n}_t$ are active at time $t$, and $\Theta^n_t=(\Theta^{1,n}_t,\dots,\Theta^{P(n),n}_t)$. With averaged weights $\bar W^n_{kj}=|D_{k,n}|^{-1}\int_{D_{k,n}}\int_{D_{j,n}}w(x,y)\,dy\,dx$, averaged input $\bar I_{k,n}(t)=|D_{k,n}|^{-1}\int_{D_{k,n}}I(t,x)\,dx$ and activation rate $\bar f_{k,n}(\theta,t)=f\bigl(\sum_j\bar W^n_{kj}\theta_j/l(j,n)+\bar I_{k,n}(t)\bigr)$, the count $\theta_k$ decreases by one at rate $\theta_k/\tau$ and increases by one at rate $l(k,n)\bar f_{k,n}/\tau$. Embed the process in $L^2(D)$ by $\nu^n_t=\sum_k\frac{\Theta^{k,n}_t}{l(k,n)}\mathbf 1_{D_{k,n}}$. Let $v_-(n)=\min_k|D_{k,n}|$ and $v_+(n)=\max_k|D_{k,n}|$ be the smallest and largest subdomain volumes, and $\ell_-(n)=\min_k l(k,n)$ and $\ell_+(n)=\max_k l(k,n)$ the smallest and largest population sizes. $\mathbb E$ denotes expectation for the $n$-th model.

**Martingale part.** Write $\nu^n_t=\nu^n_0+\int_0^t(\text{drift})\,ds+M^n_t$. The drift at time $s$ is the sum of the jump rates times the jumps $\pm l(k,n)^{-1}\mathbf 1_{D_{k,n}}$, that is, $\sum_k\tau^{-1}\bigl(\bar f_{k,n}(\Theta^n_s,s)-\Theta^{k,n}_s/l(k,n)\bigr)\mathbf 1_{D_{k,n}}$. This identity defines $M^n$, a square-integrable càdlàg martingale with values in $L^2(D)$.

**Sobolev dual spaces and Gaussian diffusions.** For $\alpha\ge0$, $H^{\alpha}(D)$ is the Sobolev space of order $\alpha$ (for non-integer $\alpha$ the interpolating Besov space), with $H^0(D)=L^2(D)$. $H^{-\alpha}(D)$ is the dual space of $H^{\alpha}(D)$. Through the continuous embedding of $L^2(D)$ into $H^{-\alpha}(D)$, $\nu^n$ and $M^n$ are regarded as $H^{-\alpha}(D)$-valued processes. A càdlàg path is right-continuous with left limits. Weak convergence of processes is convergence in distribution on the space of such paths. A centred Gaussian diffusion in $H^{-\alpha}(D)$ is a centred continuous Gaussian process with values in $H^{-\alpha}(D)$ and independent increments.

**Theorem.** Let $\alpha>d$. Assume the hypotheses of the [Wilson–Cowan neural field law of large numbers](wilson-cowan-neural-field-law-of-large-numbers.md) with convergence in mean for $r=1$, that is, together with $\sup_n\mathbb E\|\nu^n_0\|^{2}_{L^2(D)}<\infty$. Assume also that the patch volumes and sizes are asymptotically balanced,

$$\lim_{n\to\infty}\frac{v_-(n)}{v_+(n)}\,\frac{\ell_-(n)}{\ell_+(n)}=1.$$

Then the rescaled martingales $\sqrt{\ell_-(n)/v_+(n)}\,M^n$ converge weakly in the space of $H^{-\alpha}(D)$-valued càdlàg paths to a centred Gaussian diffusion, which yields a Langevin approximation of the neural field.

## Depends on

- [Wilson–Cowan neural field law of large numbers](wilson-cowan-neural-field-law-of-large-numbers.md)

## Proof depends on

None.

## Sources

- M. G. Riedler and E. Buckwar, "Laws of large numbers and Langevin approximations for stochastic neural field equations", Journal of Mathematical Neuroscience 3 (2013) 1, <https://doi.org/10.1186/2190-8567-3-1>, PMCID PMC3582461. Theorem 2.3 (Sect. 2.2).
