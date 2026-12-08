# Reflection-coupling Wasserstein contraction for Langevin diffusions and unadjusted Langevin chains

Reflection couplings combined with a concave Kantorovich metric yield explicit exponential $W_1$ contraction rates for overdamped Langevin diffusions and unadjusted Euler–Maruyama Langevin chains on $\mathbb{R}^d$ under distant dissipativity.

Let $U \in C^2(\mathbb{R}^d, \mathbb{R})$ have $L$-Lipschitz gradient ($L > 0$) and satisfy uniform distant dissipativity: there exist a continuous function $\kappa : (0, \infty) \to \mathbb{R}$ and constants $R_0 \ge 0$ and $m > 0$ such that $\langle \nabla U(x) - \nabla U(y), x - y \rangle \ge \kappa(\|x - y\|_2) \|x - y\|_2^2$ for all distinct $x, y \in \mathbb{R}^d$, with $\kappa(r) \ge m > 0$ for all $r > R_0$ (so $\liminf_{r \to \infty} \kappa(r) \ge m > 0$).

1. (Overdamped Langevin diffusion, Eberle 2016) For the semigroup $(P_t)_{t \ge 0}$ of the SDE $dX_t = -\nabla U(X_t) dt + \sqrt{2} dB_t$, reflection coupling yields an explicit concave increasing function $f : [0, \infty) \to [0, \infty)$ equivalent to the Euclidean distance and an explicit rate $c > 0$ (depending on $\kappa, R_0, m$ and independent of $d$) such that $W_f(\mu P_t, \nu P_t) \le e^{-ct} W_f(\mu, \nu)$ for all $\mu, \nu \in \mathcal{P}_1(\mathbb{R}^d)$ and $t \ge 0$.
2. (Unadjusted Langevin chain, Eberle–Majka 2019) For the Euler–Maruyama unadjusted Langevin kernel $X_{n+1} = X_n - h \nabla U(X_n) + \sqrt{2h} \xi_{n+1}$ ($\xi_{n+1} \sim \mathcal{N}(0, I_d)$) at sufficiently small step size $h \in (0, h_0)$, reflection coupling yields an explicit concave metric $d_f(x, y) = f(\|x - y\|_2)$ and rate $c_h \in (0, 1)$ such that

$$
W_f(\mu P_h^n, \nu P_h^n) \le (1 - c_h)^n \, W_f(\mu, \nu) \qquad \text{for all } \mu, \nu \in \mathcal{P}_1(\mathbb{R}^d) \text{ and } n \ge 0.
$$

## Depends on

- [Wasserstein contraction of Markov kernels](wasserstein-contraction-of-markov-kernels.md)
- [Reflection coupling of isotropic Gaussian proposals](reflection-coupling-for-gaussian-proposals.md)
- [Wasserstein convergence of Langevin Monte Carlo (Dalalyan)](../../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/langevin-monte-carlo/wasserstein-lmc-le.md)

## Proof depends on

- [Wasserstein contraction of Markov kernels](wasserstein-contraction-of-markov-kernels.md)
- [Exact coalescence probability of reflection-coupled Gaussians](reflection-coupling-maximal-gaussian-coalescence.md)
- [Wasserstein convergence of Langevin Monte Carlo (Dalalyan)](../../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/langevin-monte-carlo/wasserstein-lmc-le.md)
- [Wasserstein distance of order $p$](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)

## Expansion

Decompose into: (a) Eberle's reflection-coupling construction for the continuous-time overdamped Langevin SDE and explicit concave function $f$ solving the one-dimensional ODE $4 f''(r) - r \kappa(r) f'(r) \le -c f(r)$; (b) discrete-time reflection-maximal Gaussian coupling for the Euler–Maruyama unadjusted Langevin transition $P_h$; and (c) the Eberle–Majka general-state Kantorovich contraction theorem (Theorem 2.6 and Corollary 2.13) giving explicit $c_h$ and $h_0$ under uniform distant dissipativity.

## Sources

- A. Eberle, *Reflection couplings and contraction rates for diffusions*, Probability Theory and Related Fields 166 (2016), 851–886, Theorem 1, [DOI:10.1007/s00440-015-0673-1](https://doi.org/10.1007/s00440-015-0673-1).
- A. Eberle and M. B. Majka, *Quantitative contraction rates for Markov chains on general state spaces*, Electronic Journal of Probability 24 (2019), paper no. 26, 1–36, Theorem 2.6 and Corollary 2.13, [DOI:10.1214/19-EJP278](https://doi.org/10.1214/19-EJP278).
