# Kurtz Strong Approximation Theorem for Density-Dependent Chains

A density-dependent Markov jump process with system size $N$ and its diffusion approximation can be built on one probability space so that their paths stay within a random multiple of $\log N/N$ of each other, uniformly on any finite time interval.

Fix $d \ge 1$, finitely many jump vectors $\nu_1, \dots, \nu_M \in \mathbb{Z}^d$, and rate functions $\lambda_1, \dots, \lambda_M : \mathbb{R}^d \to [0,\infty)$ that are bounded and globally Lipschitz. Put $F(x) = \sum_{j=1}^{M} \nu_j \lambda_j(x)$. For an integer $N \ge 2$ let $Y_1, \dots, Y_M$ be independent unit-rate Poisson processes and let $X_N$ be the unique solution of the random time-change equation

$$
X_N(t) = X_N(0) + \sum_{j=1}^{M} \frac{\nu_j}{N}\, Y_j\Bigl(N \int_0^t \lambda_j(X_N(s))\, ds\Bigr),
$$

a continuous-time Markov chain on $N^{-1}\mathbb{Z}^d$ that jumps by $\nu_j/N$ at rate $N\lambda_j$. Its diffusion approximation is the process $Z_N$ solving

$$
Z_N(t) = X_N(0) + \sum_{j=1}^{M} \frac{\nu_j}{N}\, W_j\Bigl(N \int_0^t \lambda_j(Z_N(s))\, ds\Bigr) + \int_0^t F(Z_N(s))\, ds,
$$

where $W_1, \dots, W_M$ are independent standard Brownian motions; $Z_N$ is a diffusion with drift $F$ and diffusion matrix $N^{-1}\sum_j \lambda_j \nu_j \nu_j^{\top}$, equal in law to the solution of the corresponding Itô equation with noise amplitude $N^{-1/2}$.

Theorem. For every $T > 0$ the processes $Y_j$ and $W_j$ can be constructed on a common probability space, for each $N$, so that

$$
\sup_{0 \le t \le T} \lvert X_N(t) - Z_N(t) \rvert \le \Gamma_{T,N}\, \frac{\log N}{N} \quad \text{almost surely},
$$

where the random variables $\Gamma_{T,N} \ge 0$ have uniformly bounded exponential moments: there are $\theta > 0$ and $K_T < \infty$, independent of $N$, with $\mathbb{E}[e^{\theta \Gamma_{T,N}}] \le K_T$ for all $N \ge 2$. In particular $\sup_{t \le T}\lvert X_N(t) - Z_N(t)\rvert = O(\log N / N)$ in probability, an order of magnitude smaller than the fluctuation size $N^{-1/2}$ of either process.

## Context

The theorem justifies the chemical Langevin and diffusion approximations of stochastic reaction kinetics in the large-volume limit with an explicit pathwise error. Mass-action propensities are covered after truncation to a compact region containing the trajectories of interest.

## Depends on

None.

## Proof depends on

None.

## Expansion

The key input is the Komlós–Major–Tusnády coupling: a unit Poisson process $Y$ and a Brownian motion $W$ can be coupled so that $\sup_{u \ge 0} \lvert Y(u) - u - W(u) \rvert / \log(2 \vee u)$ is a random variable with an exponential moment. Writing $\tilde Y_j(u) = Y_j(u) - u$, one subtracts the two time-change equations, splits the difference into the coupling error $N^{-1}\sum_j \lvert \tilde Y_j - W_j \rvert$ evaluated at times of order $NT$, which is $O(\log N/N)$, and the increments of $W_j$ between the two random clocks, controlled by the Lévy modulus of continuity of Brownian motion. A Gronwall argument using the Lipschitz bounds on $\lambda_j$ and $F$ then closes the estimate. Prerequisites are the KMT strong approximation theorem for partial sums of i.i.d. variables with exponential moments, the random time-change representation of jump Markov processes, existence and uniqueness for the time-changed Brownian equation, and the Lévy modulus of continuity.

## Sources

- T. G. Kurtz, Strong approximation theorems for density dependent Markov chains, Stochastic Process. Appl. 6 (1978) 223–240. [doi:10.1016/0304-4149(78)90020-0](https://doi.org/10.1016/0304-4149%2878%2990020-0)
