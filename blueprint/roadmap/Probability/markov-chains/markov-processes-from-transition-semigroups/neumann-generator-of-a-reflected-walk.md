# Neumann generator of a reflected walk

For each integer $N\ge 2$, let $h=1/N$ and let $E_N=\{0,h,\ldots,1\}$. Let $Q_N$ be the one-step transition operator on functions on $E_N$: at an interior site it averages the values at the two neighboring sites, at $0$ it takes the value at $h$, and at $1$ it takes the value at $1-h$. Thus a step pointing out of the interval at an endpoint is reflected inward, not held or killed.

If $f\in C^2([0,1])$ satisfies the Neumann conditions $f'(0)=f'(1)=0$, write $P_N f$ for its restriction to $E_N$. Then

$$\lim_{N\to\infty}\left\|N^2(Q_N-I)P_N f-\tfrac12 P_N f''\right\|_{\infty,E_N}=0.$$

The norm is the maximum of the absolute values on the grid. This is the consistency of the rescaled discrete generators, not by itself convergence of the transition operators or of the paths.

## Depends on

- [Transition kernel of a stochastic matrix](../finite-markov-chains/finite-chain-kernel.md), for the interpretation of $Q_N$ as a discrete transition operator.
- Twice continuously differentiable functions on a closed interval, with one-sided derivatives at its endpoints.

## Proof depends on

- Taylor expansion with integral remainder and uniform continuity of the second derivative on a compact interval.

## Proof

At an interior grid point $x$, the linear terms in the Taylor expansions of $f(x+h)$ and $f(x-h)$ cancel when averaged. At $0$ and $1$ the relevant expansion is one-sided, and its linear term is zero by the Neumann condition. In both cases the quadratic term in $(Q_N-I)P_N f$ is $h^2 f''(x)/2$.

Let $\omega(h)$ be the supremum of $|f''(y)-f''(x)|$ over $x,y\in[0,1]$ with $|x-y|\le h$. Each of these Taylor expansions differs from its quadratic approximation by at most $h^2\omega(h)/2$, by integrating $f''(y)-f''(x)$ along the step. The same bound applies to their average at interior sites. After multiplication by $N^2=h^{-2}$ the error is uniformly at most $\omega(h)/2$, which tends to zero.

## Sources

- H. F. Trotter, [*Approximation of semi-groups of operators*](https://msp.org/pjm/1958/8-4/pjm-v8-n4-p20-s.pdf), Pacific Journal of Mathematics 8 (1958), 887–919, §6, equations (6.6)–(6.7) for the uniform generator comparison by a Taylor remainder, and the reflecting-boundary specialization of the elastic-barrier example on pp. 914–915. The calculation here uses that reflection rule at both ends of the interval.
