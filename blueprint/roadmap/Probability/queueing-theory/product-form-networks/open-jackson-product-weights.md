# Product weights for an open Jackson network

Given an open Jackson network with single servers and a strictly positive traffic solution $\Lambda$ with $\Lambda_i<\mu_i$ for every station $i$, put $\rho_i=\Lambda_i/\mu_i$. The Jackson product weights on the queue-length state space $S=\mathbb Z_{\ge0}^N$ are

$$
\pi(n)=\prod_{i=1}^N (1-\rho_i)\rho_i^{n_i}\qquad(n\in S).
$$

Each factor uses the geometric law on the number of failures, starting at zero, rather than the number of trials, starting at one.

## Depends on

- [Open Jackson network with single servers](open-jackson-network.md)
- [Traffic equations for an open Jackson network](open-jackson-traffic-equations.md)
- [Geometric number of trials](../../distributions/discrete/geometric-distribution/geometric-trials-pmf.md): evaluate the trial mass at $n_i+1$ with success parameter $1-\rho_i$.

## Sources

- F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley (1979), [author's copy, §2.4, pp. 49–50 and 54, Theorem 2.4, equation (2.10), and “Optimal allocation of effort”](https://www.statslab.cam.ac.uk/~fpk1/BOOKS/book/ch2.pdf): product weights and their normalized single-server factors.
