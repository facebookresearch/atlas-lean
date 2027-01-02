# Optimal scaling of random-walk Metropolis: diffusion limit and acceptance rate 0.234

For random-walk Metropolis on high-dimensional product targets with proposal variance proportional to one over the dimension, each coordinate converges to a Langevin diffusion whose speed is maximized at acceptance rate 0.234.

**Theorem (Roberts–Gelman–Gilks).** Let $f$ be a positive probability density on $\mathbb{R}$ with $(\log f)'$ Lipschitz and $E_f[(f'/f)^8]<\infty$, $E_f[(f''/f)^4]<\infty$, and set $I=E_f[((\log f)'(X))^2]$. For each $d$ let $\pi_d(x)=\prod_{i=1}^df(x_i)$ and run random-walk Metropolis with proposal $N(x,\frac{\ell^2}{d}I_d)$, $\ell>0$, started from $\pi_d$. Let $U_t^{d}$ be the first coordinate of the chain at step $\lfloor td\rfloor$. Then $U^d\Rightarrow U$ in the Skorokhod topology, where $U$ is the stationary Langevin diffusion

$$
dU_t=\tfrac12h(\ell)(\log f)'(U_t)\,dt+h(\ell)^{1/2}dB_t,\qquad h(\ell)=2\ell^2\,\Phi\Bigl(-\frac{\ell\sqrt I}{2}\Bigr),
$$

with $\Phi$ the standard normal distribution function. The speed $h$ is maximized at $\hat\ell\approx2.38/\sqrt I$, and the asymptotic acceptance rate $2\Phi(-\hat\ell\sqrt I/2)$ at this value is approximately $0.234$.

The rule of thumb is to tune random-walk proposals so that about a quarter of moves are accepted; the efficiency loss is small for acceptance rates between about 0.15 and 0.4.

## Expansion

Compute the generator of the sped-up first coordinate as an expectation over the other $d-1$ coordinates, which form a stationary background. Show that the log acceptance ratio is asymptotically normal with mean $-\ell^2I/2$ and variance $\ell^2I$ by a central limit theorem over coordinates, uniformly on sets of high stationary probability. Derive convergence of generators on smooth test functions to that of the limiting diffusion, then weak convergence of processes by a martingale-problem argument. Optimize $h(\ell)$ numerically.

## Depends on

- [Metropolis–Hastings with densities is reversible](../../markov-chain-monte-carlo/metropolis-hastings-with-densities/mh-density-reversibility.md)

## Proof depends on

- [Metropolis–Hastings with densities is reversible](../../markov-chain-monte-carlo/metropolis-hastings-with-densities/mh-density-reversibility.md)

## Sources

- G. O. Roberts, A. Gelman and W. R. Gilks, *Weak convergence and optimal scaling of random walk Metropolis algorithms*, Annals of Applied Probability 7(1) (1997), 110–120, Theorem 1.1, <https://doi.org/10.1214/aoap/1034625254>.
