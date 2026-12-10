# Wilson–Cowan neural field law of large numbers

This page asks whether the deterministic Wilson–Cowan neural field is the limit of stochastic jump models of neuron populations placed on ever finer partitions of a spatial domain as the populations grow. It also asks in which stochastic sense the microscopic activity approaches the field on a finite time interval.

**Macroscopic model.** On a bounded domain $D\subset\mathbb R^d$ with Lipschitz boundary, the Wilson–Cowan neural field is

$$\tau\,\partial_t\nu(t,x)=-\nu(t,x)+f\Bigl(\int_D w(x,y)\nu(t,y)\,dy+I(t,x)\Bigr),$$

with $\tau>0$, $w\in L^2(D\times D)$, input $I$, and a gain function $f\ge 0$ that is bounded and globally Lipschitz. We write $\nu(t)=\nu(t,\cdot)\in L^2(D)$ for its solution with initial value $\nu(0)\in L^2(D)$.

**Microscopic model.** For each $n$, partition (most of) $D$ into $P(n)$ non-overlapping, measurable and convex subdomains $D_{k,n}$, $k=1,\dots,P(n)$. Here "most of" means that the part of $D$ which the subdomains leave uncovered has vanishing volume in the limit:

$$\lim_{n\to\infty}\Bigl|D\setminus\bigcup_{k=1}^{P(n)}D_{k,n}\Bigr|=0 .$$

Each $D_{k,n}$ has volume $|D_{k,n}|$ and indicator function $\mathbf 1_{D_{k,n}}$. The $k$-th subdomain holds $l(k,n)$ neurons, of which $\Theta^{k,n}_t$ are active at time $t$. With averaged weights $\bar W^n_{kj}=|D_{k,n}|^{-1}\int_{D_{k,n}}\int_{D_{j,n}}w(x,y)\,dy\,dx$, averaged input $\bar I_{k,n}(t)=|D_{k,n}|^{-1}\int_{D_{k,n}}I(t,x)\,dx$ and activation rate $\bar f_{k,n}(\theta,t)=f\bigl(\sum_j\bar W^n_{kj}\theta_j/l(j,n)+\bar I_{k,n}(t)\bigr)$, the count $\theta_k$ decreases by one at rate $\theta_k/\tau$ and increases by one at rate $l(k,n)\bar f_{k,n}/\tau$. Embed the process in $L^2(D)$ by $\nu^n_t=\sum_k\frac{\Theta^{k,n}_t}{l(k,n)}\mathbf 1_{D_{k,n}}$. Let $\delta_+(n)$ be the largest diameter of a subdomain and $\ell_-(n)=\min_k l(k,n)$ the smallest population size. $\mathbb P$ and $\mathbb E$ denote probability and expectation for the $n$-th model. $H^1(D)$ is the Sobolev space of functions in $L^2(D)$ with square-integrable first derivatives. $L^2_{\mathrm{loc}}(\mathbb R_+,H^1(D))$ is the space of $H^1(D)$-valued functions of time that are square integrable over bounded time intervals.

**Theorem.** Assume $I\in L^2_{\mathrm{loc}}(\mathbb R_+,H^1(D))$, $\nu^n_0\to\nu(0)$ in probability in $L^2(D)$, $\mathbb E\,\Theta^{k,n}_0\le l(k,n)$, and

$$\lim_{n\to\infty}\delta_+(n)=0,\qquad\lim_{n\to\infty}\ell_-(n)=\infty .$$

Then for all $T,\epsilon>0$,

$$\lim_{n\to\infty}\mathbb P\Bigl[\sup_{t\in[0,T]}\|\nu^n_t-\nu(t)\|_{L^2(D)}>\epsilon\Bigr]=0,$$

and if moreover $\sup_n\mathbb E\|\nu^n_0\|^{2r}_{L^2(D)}<\infty$ for some $r\ge 1$, then $\mathbb E\sup_{t\le T}\|\nu^n_t-\nu(t)\|^r_{L^2(D)}\to 0$.

## Depends on

None.

## Proof depends on

- [Gronwall inequality in integral form](../../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

The proof compares the martingale decomposition $\nu^n_t=\nu^n_0+\int_0^t(\text{drift})\,ds+M^n_t$ of $\nu^n$ with the integral form of the Wilson–Cowan equation. Each jump changes $\nu^n$ by $\pm l(k,n)^{-1}\mathbf 1_{D_{k,n}}$, so the quadratic variation of $M^n$ is of order $1/\ell_-(n)$ and the martingale vanishes; the drift differs from the Wilson–Cowan vector field by spatial averaging errors controlled by $\delta_+(n)$ via the Poincaré inequality, and Lipschitz continuity of $f$ with Gronwall's inequality closes the estimate. The limit does not depend on the exact microscopic rates: replacing $f$ by any $f_n\to f$ uniformly gives the same law of large numbers.

## Sources

- M. G. Riedler and E. Buckwar, "Laws of large numbers and Langevin approximations for stochastic neural field equations", Journal of Mathematical Neuroscience 3 (2013) 1, <https://doi.org/10.1186/2190-8567-3-1>, PMCID PMC3582461. Theorem 2.1 (Sect. 2.1).
