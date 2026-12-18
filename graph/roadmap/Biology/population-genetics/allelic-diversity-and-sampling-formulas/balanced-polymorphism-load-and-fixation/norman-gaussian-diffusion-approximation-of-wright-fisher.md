# Norman's Gaussian diffusion approximation for Wright–Fisher models with selection

When selection per generation is not small, the Wright–Fisher allele frequency stays near the deterministic selection trajectory and its fluctuations, scaled by $\sqrt N$, converge to a Gaussian diffusion; Norman proved this, justifying Gaussian approximations outside the Kimura diffusion regime.

Let $X^N_t \in [0,1]$ be the allele frequency in a Wright–Fisher model of $N$ genes with fixed frequency-dependent selection map $f : [0,1] \to [0,1]$ of class $C^2$ (independent of $N$), so that $\mathbb{E}[X^N_{t+1} \mid X^N_t = x] = f(x)$ and $\operatorname{Var}(X^N_{t+1} \mid X^N_t = x) = f(x)(1 - f(x))/N$, with $X^N_0 = x_0$, and let $x_t$ solve $x_{t+1} = f(x_t)$.

**Theorem (Norman, 1975).** Under the hypotheses above, for every fixed horizon $T$, the rescaled fluctuations $Z^N_t = \sqrt N\,(X^N_t - x_t)$, $0 \le t \le T$, converge in distribution as $N \to \infty$ to the Gaussian process with

$$
Z_{t+1} = f'(x_t)\,Z_t + \sqrt{f(x_t)(1 - f(x_t))}\,\xi_{t+1}, \qquad Z_0 = 0,
$$

where $\xi_1, \xi_2, \dots$ are independent standard normal variables; the analogous continuous-time statement with time rescaled by the selection strength gives a time-inhomogeneous Gaussian diffusion.

## Depends on

- [Neutral Wright–Fisher transition matrix](../../wright-fisher-markov-chain/wright-fisher.md)

## Proof depends on

- [Neutral Wright–Fisher transition matrix](../../wright-fisher-markov-chain/wright-fisher.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Deterministic recursion as the law of large numbers limit.
2. Central limit scaling of fluctuations.
3. Convergence to a time-inhomogeneous Gaussian diffusion.

## Sources

- [M. F. Norman, *Approximation of stochastic processes by Gaussian diffusions, and applications to Wright-Fisher genetic models*, SIAM J. Appl. Math. 29 (1975), 225–242](https://doi.org/10.1137/0129021)
