# Roberts-Gelman-Gilks Optimal Acceptance Rate 0.234

For random-walk Metropolis on high-dimensional product targets with proposal variance $\ell^2/d$, each coordinate of the time-accelerated chain converges to a Langevin diffusion whose speed is maximized when the acceptance rate is about $0.234$.

Let $f = e^{g}$ be a positive probability density on $\mathbb{R}$ with $g \in C^2(\mathbb{R})$, $g'$ Lipschitz, $\mathbb{E}_f[(g')^8] < \infty$ and $\mathbb{E}_f[(g'')^4] < \infty$, and let $I = \mathbb{E}_f[(g')^2] \in (0,\infty)$. For $d \ge 1$ let $\pi_d(x) = \prod_{i=1}^d f(x_i)$ on $\mathbb{R}^d$. Random-walk Metropolis with parameter $\ell > 0$ proposes $Y = X_n + \frac{\ell}{\sqrt{d}}Z_{n+1}$ with i.i.d. $Z_n \sim N(0,I_d)$ and sets $X_{n+1} = Y$ with probability $\min\{1, \pi_d(Y)/\pi_d(X_n)\}$, otherwise $X_{n+1} = X_n$. Start the chain in stationarity, $X_0 \sim \pi_d$, and define the process $U^d_t = X_{\lfloor td \rfloor, 1}$, the first coordinate with time accelerated by $d$.

Then, as $d\to\infty$, $U^d$ converges weakly in the Skorokhod space $D([0,\infty);\mathbb{R})$ to the stationary Langevin diffusion

$$
dU_t = \frac{\mathfrak{h}(\ell)}{2}\, g'(U_t)\, dt + \sqrt{\mathfrak{h}(\ell)}\, dB_t, \qquad U_0 \sim f, \qquad \mathfrak{h}(\ell) = 2\ell^2\,\Phi\!\left(-\frac{\ell\sqrt{I}}{2}\right),
$$

where $B$ is a standard Brownian motion and $\Phi$ the standard normal distribution function. The expected acceptance rate converges to $a(\ell) = 2\Phi(-\ell\sqrt{I}/2)$. The speed $\mathfrak{h}$ has a unique maximizer $\ell^* = 2u^*/\sqrt{I} \approx 2.38/\sqrt{I}$, where $u^* \approx 1.19$ is the unique positive root of $2\Phi(-u) = u\,\varphi(u)$ with $\varphi = \Phi'$, and $a(\ell^*) \approx 0.234$ independently of $f$.

## Context

This is the origin of the ubiquitous 0.234 acceptance-rate rule for tuning random-walk Metropolis in molecular and statistical Monte Carlo. It also shows that the cost of random-walk Metropolis grows linearly in dimension.

## Depends on

None.

## Proof depends on

None.

## Expansion

Show that the generator of $U^d$, applied to smooth compactly supported functions of the first coordinate, converges uniformly on sets of high $\pi_d$-probability to the generator of the limiting diffusion. The key estimate is that the log acceptance ratio contributed by coordinates $2,\dots,d$ is asymptotically $N(-\ell^2 I/2, \ell^2 I)$ by a law of large numbers and central limit theorem, giving the factor $\mathbb{E}\min\{1, e^{N(-\ell^2I/2,\ell^2I)}\} = 2\Phi(-\ell\sqrt{I}/2)$. A Taylor expansion of the first coordinate's contribution, using the moment bounds on $g'$ and $g''$, yields the drift and diffusion terms. Weak convergence then follows from generator convergence via the Ethier-Kurtz theorem. The optimization substitutes $u = \ell\sqrt{I}/2$ and maximizes $u^2\Phi(-u)$. Prerequisites include the Ethier-Kurtz generator convergence theorem in the Skorokhod topology and uniform central limit estimates.

## Sources

- [G. O. Roberts, A. Gelman, W. R. Gilks, Weak convergence and optimal scaling of random walk Metropolis algorithms, Ann. Appl. Probab. 7 (1997) 110-120](https://doi.org/10.1214/aoap/1034625254)
