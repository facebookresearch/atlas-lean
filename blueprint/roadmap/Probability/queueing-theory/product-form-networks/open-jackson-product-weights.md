# Product weights for an open Jackson network

Given an open Jackson network with single servers and a traffic solution $\Lambda$ with $0\le\Lambda_i<\mu_i$ for every station $i$, put $\rho_i=\Lambda_i/\mu_i$. The Jackson product weights on the queue-length state space $S=\mathbb Z_{\ge0}^N$ are

$$
\pi(n)=\prod_{i=1}^N (1-\rho_i)\rho_i^{n_i}\qquad(n\in S).
$$

Each factor uses the geometric law on the number of failures, starting at zero, rather than the number of trials, starting at one. The zeroth power is $1$ also when $\rho_i=0$.

## Depends on

- [Open Jackson network with single servers](open-jackson-network.md)
- [Traffic equations for an open Jackson network](open-jackson-traffic-equations.md)
- [Geometric number of trials](../../distributions/discrete/geometric-distribution/geometric-trials-pmf.md): evaluate the trial mass at $n_i+1$ with success parameter $1-\rho_i$.

## Sources

- H. Daduna, [*Stochastic Networks with Product Form Equilibrium*](https://doi.org/10.1016/S0169-7161(01)19013-9), *Handbook of Statistics* 19 (2001), Theorem 2.6, p. 314, equation (3) and the displayed formula for $\pi_j$: the product and its normalized factors, here with one server at each station.
